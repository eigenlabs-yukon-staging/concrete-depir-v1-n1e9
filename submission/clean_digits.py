"""clean_digits: one shared, NOT-free, padding-free mixed-radix digit unpacker and one-hot indicator decoder.

Standard library only; standalone (place this file next to the cost script that imports it). Builds on the caller's
reference Circuit (`rc` = the reference_circuits module, `c` = an rc.Circuit).

Valid input set: index in [0, cap) (cap defaults to prod(sizes)); field p is digit_p in [0, sizes[p]), position 0
least significant, the last field is the remaining quotient.

Public API:
  digits(rc, c, index, sizes, cap=None, decoded=None)        mixed-radix digits of the index
  decode(rc, c, bits, K, reduced=False)                      one-hot indicators of a digit (reduced: letter 0 omitted)
  digit_indicators(rc, c, index, sizes, cap=None, modes='full')   the composition (recommended)
  digit_indicator_circuit(rc, radices)                       all fields reduced: (circuit, index wires, {(p, g): wire})
  decode_size(K, reduced=False)                              closed form
  digits_size / digit_indicators_size(rc, ...)               built counts (equal to the built circuit)
  certify(rc, sizes, cap=None, modes='full', odc_path=...)   exhaustive odc_scan over every valid index

Construction (why it is clean; the full argument accompanies the proof):
  * Division by a constant K = 2^tz * K_odd: the low tz bits are wires; the odd part uses the range-aware
    carry-delta restoring divider (one step per dividend bit). A step's input xv = 2 r + bit takes exactly the
    values [0, xmax] (xmax = min(2 K_odd - 1, (bound - 1) >> j)) over the valid set, so each step is built from a
    template that has been pruned to a fixed point exactly over [0, xmax] ({0, 1, a, ~a, b, ~b} replacements and
    equal-function merges, checked on every reachable xv). Templates are cached by (divisor, width, xmax, flags).
  * Remainder fields that feed a decoder whose top input bit is a don't-care (K >= 5, K not a power of two,
    K != 2^k + 1) build the top remainder bit of the last step as xv[d-1] XOR carry_{d-1} (`top_dc`).
  * Full decoder = decode_clean (2K-4, or 2K-5 at K = 2^k+1). Reduced decoder (letter 0 omitted): letter h
    tests only the low width(r) bits when 2 <= r <= h/2 (the other low bits are 0 on [h, K)), and is the top bit
    itself when r = 1; size 2K-5 (r >= 2), 2K-7 (r = 1) for K >= 5, with the drop0 saving when 2 <= r <= h/2.
    When both the top_dc divider rule and the reduced drop0 rule apply to one field they conflict (the reduced h
    test then sees flipped top bits); the module uses top_dc there (same saving, checked clean).
"""
from functools import lru_cache
from math import prod

MOVED = [[sum(((table >> (2 * (x ^ na) + (y ^ nb))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
          for na in (0, 1) for nb in (0, 1)] for table in range(16)]
SWAPPED = [sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1)) for table in range(16)]
CONST = -1                      # literal (CONST, 0) is 0, (CONST, 1) is 1
ZERO_L, ONE_L = (CONST, 0), (CONST, 1)


def width(count):
    return (count - 1).bit_length()


def ceil_div(value, divisor):
    return -(-value // divisor)


def _or_range(a, b):
    """Bitwise OR of all integers in [a, b] (0 <= a <= b)."""
    return a if a == b else a | b | ((1 << (a ^ b).bit_length()) - 1)


# ------------------------------------------------------------------ literal IR
class IR:
    """Gates over refs: refs 0..n_in-1 are inputs, ref n_in + k is gate k. A literal is (ref, neg). Stored gate
    tables are canonical (f(0,0) = 0, a < b); polarity lives in literals and is fixed at emission."""
    __slots__ = ('n_in', 'gates', 'memo')

    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []
        self.memo = {}

    def g(self, t, a, b):
        wa, na = a
        wb, nb = b
        if na:
            t = MOVED[t][2]
        if nb:
            t = MOVED[t][1]
        if wa == CONST and wb == CONST:
            return ONE_L if t & 1 else ZERO_L
        if wa == CONST:
            g0, g1 = t & 1, (t >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wb, g0)
        if wb == CONST:
            g0, g1 = t & 1, (t >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, g0)
        if wa == wb:
            g0, g1 = t & 1, (t >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else (wa, g0)
        if wa > wb:
            wa, wb = wb, wa
            t = SWAPPED[t]
        if t == 0:
            return ZERO_L
        if t == 15:
            return ONE_L
        if t == 0b1100:
            return (wa, 0)
        if t == 0b0011:
            return (wa, 1)
        if t == 0b1010:
            return (wb, 0)
        if t == 0b0101:
            return (wb, 1)
        neg = t & 1
        if neg:
            t ^= 15
        key = (t, wa, wb)
        r = self.memo.get(key)
        if r is None:
            r = self.n_in + len(self.gates)
            self.gates.append(key)
            self.memo[key] = r
        return (r, neg)

    def AND(self, a, b): return self.g(0b1000, a, b)
    def XOR(self, a, b): return self.g(0b0110, a, b)


def _neg(lit):
    return (lit[0], lit[1] ^ 1)


# ------------------------------------------------------------------ exact template pruning
def _input_vectors(n_in, states):
    """vec[k] has bit s set iff bit k of state s is 1, for s in [0, states)."""
    full = (1 << states) - 1
    out = []
    for k in range(n_in):
        period = 1 << (k + 1)
        if (1 << k) >= states:
            out.append(0)
            continue
        v = ((1 << (1 << k)) - 1) << (1 << k)          # one period: 2^k zeros then 2^k ones
        span = period
        while span < states:
            v |= v << span
            span <<= 1
        out.append(v & full)
    return out


def _eval(ir, ivec, full):
    val = list(ivec)
    for t, a, b in ir.gates:
        x, y = val[a], val[b]
        r = 0
        if t & 2:
            r |= ~x & y
        if t & 4:
            r |= x & ~y
        if t & 8:
            r |= x & y
        val.append(r & full)
    return val


def _lv(val, lit, full):
    if lit[0] == CONST:
        return full if lit[1] else 0
    v = val[lit[0]]
    return (v ^ full) if lit[1] else v


def _rebuild(ir, outs, subst):
    """Re-emit `ir` with gate refs in `subst` replaced by literals (constants fold); drop dead gates."""
    new = IR(ir.n_in)
    mp = {i: (i, 0) for i in range(ir.n_in)}
    need = set()
    stack = [l[0] for l in outs if l[0] >= ir.n_in]
    while stack:
        u = stack.pop()
        if u in need:
            continue
        need.add(u)
        if u in subst:
            s = subst[u]
            if s[0] >= ir.n_in:
                stack.append(s[0])
            continue
        _, a, b = ir.gates[u - ir.n_in]
        for x in (a, b):
            if x >= ir.n_in:
                stack.append(x)

    def lit_of(l):
        if l[0] == CONST:
            return l
        m = mp[l[0]]
        return (m[0], m[1] ^ l[1])

    for k, (t, a, b) in enumerate(ir.gates):
        u = ir.n_in + k
        if u not in need:
            continue
        if u in subst:
            mp[u] = lit_of(subst[u])
        else:
            mp[u] = new.g(t, mp[a], mp[b])
    return new, [lit_of(l) for l in outs]


def prune_exact(ir, outs, states):
    """Fixed-point single-gate pruning of `ir` so that every output literal keeps its value on every input state in
    [0, states): each gate is tried against {0, 1, a, ~a, b, ~b} and against any earlier wire (or its complement)
    with the same value on all states. Returns (ir, outs); afterwards no such replacement exists."""
    full = (1 << states) - 1
    ivec = _input_vectors(ir.n_in, states)
    while True:
        val = _eval(ir, ivec, full)
        ref = [_lv(val, l, full) for l in outs]
        changed = False
        # equal-function merges (sweep)
        seen = {}
        subst = {}
        for u in range(ir.n_in + len(ir.gates)):
            v = val[u]
            if v in seen:
                if u >= ir.n_in:
                    subst[u] = (seen[v], 0)
                continue
            nv = v ^ full
            if nv in seen and u >= ir.n_in:
                subst[u] = (seen[nv], 1)
                continue
            if u >= ir.n_in and (v == 0 or v == full):
                subst[u] = (CONST, 1 if v else 0)
                continue
            seen[v] = u
        if subst:
            ir, outs = _rebuild(ir, outs, subst)
            continue
        # observability: single-gate replacement by const / own input literal (only the fan-out cone is re-evaluated)
        n = ir.n_in
        cons = [[] for _ in range(n + len(ir.gates))]
        for k2, (t2, a2, b2) in enumerate(ir.gates):
            cons[a2].append(n + k2)
            if b2 != a2:
                cons[b2].append(n + k2)
        out_refs = {}
        for i, l in enumerate(outs):
            if l[0] != CONST:
                out_refs.setdefault(l[0], []).append(i)
        for k in range(len(ir.gates) - 1, -1, -1):
            u = n + k
            t, a, b = ir.gates[k]
            for cand in (ZERO_L, ONE_L, (a, 0), (a, 1), (b, 0), (b, 1)):
                newv = _lv(val, cand, full)
                if newv == val[u]:
                    continue
                chg = {u: newv}
                frontier = [u]
                ok = True
                import heapq
                heap = []
                for x in cons[u]:
                    heapq.heappush(heap, x)
                done = set()
                while heap and ok:
                    x = heapq.heappop(heap)
                    if x in done:
                        continue
                    done.add(x)
                    t2, a2, b2 = ir.gates[x - n]
                    xa = chg.get(a2, val[a2])
                    xb = chg.get(b2, val[b2])
                    r = 0
                    if t2 & 2:
                        r |= ~xa & xb
                    if t2 & 4:
                        r |= xa & ~xb
                    if t2 & 8:
                        r |= xa & xb
                    r &= full
                    if r == val[x]:
                        continue
                    chg[x] = r
                    for y in cons[x]:
                        heapq.heappush(heap, y)
                for x, nv in chg.items():
                    if x in out_refs:
                        ok = False
                        break
                if ok:
                    ir, outs = _rebuild(ir, outs, {u: cand})
                    changed = True
                    break
            if changed:
                break
        if not changed:
            return ir, outs


def _instantiate(dst, tpl, tpl_outs, in_lits):
    mp = list(in_lits)

    def lit_of(l):
        if l[0] == CONST:
            return l
        m = mp[l[0]]
        return (m[0], m[1] ^ l[1])

    for t, a, b in tpl.gates:
        mp.append(dst.g(t, mp[a], mp[b]))
    return [lit_of(l) for l in tpl_outs]


# ------------------------------------------------------------------ divider steps
def _build_step(ir, xv, divisor, xmax, is_last, j_pos, small_m, top_dc):
    """One range-aware carry-delta restoring step (range-aware body). Returns (ge, new_r[0..d-1])."""
    d = width(divisor)
    w_xv = len(xv)
    w_diff = (xmax - divisor).bit_length()
    neg_w = (1 << w_xv) - divisor
    carry = ZERO_L
    carries = [ZERO_L] * w_xv
    for p in range(w_xv):
        carries[p] = carry
        kb = (neg_w >> p) & 1
        carry = ir.g(0b1110 if kb else 0b1000, xv[p], carry)
    ge = carry
    pre_or = _or_range(divisor, xmax)
    new_r = []
    for p in range(d):
        if p == 0:
            new_r.append(ir.XOR(xv[0], ge))
        elif p >= w_diff:
            new_r.append(xv[p] if not ((pre_or >> p) & 1) else ir.g(0b0100, xv[p], ge))
        elif p == d - 1 and is_last and top_dc and not ((neg_w >> p) & 1) and carries[p] != ZERO_L:
            new_r.append(ir.XOR(xv[p], carries[p]))          # top_dc
        elif j_pos and p == d - 1 and small_m:
            new_r.append(ir.XOR(xv[p], ge))
        else:
            kb = (neg_w >> p) & 1
            delta = ir.g(0b0100 if kb else 0b1000, ge, carries[p])
            new_r.append(ir.XOR(xv[p], delta))
    return ge, new_r


PRUNE_STATE_LIMIT = 1 << 20      # exact template pruning for steps with at most this many reachable xv values


@lru_cache(maxsize=None)
def step_template(divisor, w_xv, xmax, is_last, j_pos, top_dc, prune=True):
    """Cached step template: (ir, outs) over w_xv inputs, outs = [ge] + new_r, pruned exactly over xv in [0, xmax]."""
    small_m = (3 * divisor <= (1 << (width(divisor) + 1)))
    ir = IR(w_xv)
    ge, new_r = _build_step(ir, [(i, 0) for i in range(w_xv)], divisor, xmax, is_last, j_pos, small_m, top_dc)
    outs = [ge] + new_r
    if prune and xmax + 1 <= PRUNE_STATE_LIMIT:
        ir, outs = prune_exact(ir, outs, xmax + 1)
    return ir, tuple(outs)


def _divide(ir, lits, divisor, qbits, bound, top_dc, prune):
    """Quotient (qbits literals) and remainder (width(divisor) literals) of the value `lits` in [0, bound)."""
    w = width(divisor)
    if divisor & (divisor - 1) == 0:
        return list(lits[w:w + qbits]), list(lits[:w])
    tz = (divisor & -divisor).bit_length() - 1
    if tz > 0:
        q, r_hi = _divide(ir, lits[tz:], divisor >> tz, qbits, ceil_div(bound, 1 << tz), top_dc, prune)
        return q, list(lits[:tz]) + r_hi
    l = len(lits)
    d = w
    bound = min(bound, 1 << l)
    r_cur, rmax = [], 0
    q = [ZERO_L] * l
    first = True
    for j in range(l - 1, -1, -1):
        xv = [lits[j]] + r_cur
        xmax = min(2 * rmax + 1, (bound - 1) >> j)
        if xmax < divisor:
            r_cur, rmax = xv, xmax
            continue
        # Only the first non-skipped step reads exact values (raw dividend bits), so only its reachable set is the
        # interval [0, xmax]; later steps may see the 'small_m' encoded remainders, so they are not pruned.
        tpl, touts = step_template(divisor, len(xv), xmax, j == 0, j > 0, top_dc and j == 0, prune and first)
        first = False
        outs = _instantiate(ir, tpl, touts, xv)
        q[j] = outs[0]
        r_cur = outs[1:]
        rmax = min(divisor - 1, xmax)
    r_cur = (r_cur + [ZERO_L] * d)[:d]
    return q[:qbits], r_cur


def decoder_top_dc(K, reduced=False):
    """True iff the decoder of K ignores its top bit on part of [0, K) (K >= 5, not 2^k, not 2^k + 1)."""
    if K < 5 or K & (K - 1) == 0:
        return False
    return K - (1 << (width(K) - 1)) != 1


def effective_sizes(sizes, cap):
    """Number of values field p actually takes over index in [0, cap): K_p if its dividend bound is >= K_p (every
    residue occurs), else that bound; the last field takes ceil(cap / prod(other sizes)) values."""
    eff, rem = [], cap
    for pos, size in enumerate(sizes):
        eff.append(min(size, rem))
        rem = ceil_div(rem, size)
    return eff


def _digits_ir(ir, lits, sizes, cap, top_dc_flags, prune=True):
    cur = list(lits)
    rem = cap
    out = []
    for pos, size in enumerate(sizes):
        if pos + 1 == len(sizes):
            k = width(min(size, rem))
            out.append((cur + [ZERO_L] * k)[:k])
        else:
            nxt = ceil_div(rem, size)
            cur, dig = _divide(ir, cur, size, width(nxt), rem, bool(top_dc_flags[pos]) and rem >= size, prune)
            out.append(dig[:width(min(size, rem))])
            rem = nxt
    return out


# ------------------------------------------------------------------ decoders
def _decode_ir(ir, bits, K, reduced, drop0=True, labels=None):
    """One-hot indicators of a digit in [0, K) as literals; index 0 is None when reduced."""
    if K <= 1:
        return [None] if reduced else [ONE_L][:K]
    b = list(bits)
    if K == 2:
        return [None if reduced else _neg(b[0]), b[0]]
    if K == 3:
        return [None if reduced else ir.g(0b0001, b[1], b[0]), b[0], b[1]]
    w = width(K)
    h = 1 << (w - 1)
    r = K - h
    memo = {}

    def node(u, t):                       # [low t+1 bits of digit == u]
        key = (u, t)
        if key not in memo:
            lit = b[t] if (u >> t) & 1 else _neg(b[t])
            memo[key] = lit if t == 0 else ir.AND(node(u & ((1 << t) - 1), t - 1), lit)
        return memo[key]

    top = b[w - 1]
    if w == 2:
        e2 = [None if (reduced and v == 0) else node(v, 1) for v in range(4)]
        if labels is not None:
            for (u_, t_), l_ in memo.items():
                labels.setdefault(l_[0], ('node', u_, t_))
            for v_, l_ in enumerate(e2):
                if l_ is not None:
                    labels[l_[0]] = ('out', v_)
        return e2
    e = [None] * K
    for v in range(h):
        if v == 0 and reduced:
            continue
        e[v] = ir.AND(node(v, w - 2), _neg(top)) if v < r else node(v, w - 2)
    if r == 1:
        e[h] = top
    else:
        for v in range(r):
            if v == 0 and reduced and drop0 and r <= h // 2:
                e[h] = ir.AND(node(0, width(r) - 1), top)
            else:
                e[h + v] = ir.AND(node(v, w - 2), top)
    if labels is not None:
        for (u_, t_), l_ in memo.items():
            labels.setdefault(l_[0], ('node', u_, t_))
        for v_, l_ in enumerate(e):
            if l_ is not None:
                labels[l_[0]] = ('out', v_)
    return e


def decode_size(K, reduced=False, drop0=True):
    """Closed-form gate count of the decoder (full: decode_clean_size)."""
    if K <= 2:
        return 1 if (K == 2 and not reduced) else 0
    if K == 3:
        return 0 if reduced else 1
    if K == 4:
        return 3 if reduced else 4
    w = width(K)
    h = 1 << (w - 1)
    r = K - h
    full = 2 * K - 5 if r == 1 else 2 * K - 4
    if not reduced:
        return full
    if r == 1:
        return full - 2                     # e[0] and the leaf [low == 0]
    return full - 1 - int(drop0 and r <= h // 2)


# ------------------------------------------------------------------ emission into the caller's circuit
def _emit(rc, c, ir, in_wires, out_lits, raw=False):
    """Emit the gates of `ir` reachable from `out_lits` into c, choosing each gate's polarity so that every output
    is a positive wire where possible (a gate wanted negated as an output is stored complemented; consumers absorb
    the inversion). Returns the output wires (rc.ZERO / rc.ONE for constants)."""
    n = ir.n_in
    need = set()
    stack = [l[0] for l in out_lits if l is not None and l[0] >= n]
    while stack:
        u = stack.pop()
        if u in need:
            continue
        need.add(u)
        _, a, b = ir.gates[u - n]
        if a >= n:
            stack.append(a)
        if b >= n:
            stack.append(b)
    pos_out, neg_out = set(), set()
    for l in out_lits:
        if l is not None and l[0] >= n:
            (neg_out if l[1] else pos_out).add(l[0])
    flip = set() if raw else {u for u in neg_out if u not in pos_out}
    wire = {}
    for i in range(n):
        wire[i] = in_wires[i]
    for k, (t, a, b) in enumerate(ir.gates):
        u = n + k
        if u not in need:
            continue
        na = 1 if a in flip else 0
        nb = 1 if b in flip else 0
        tt = MOVED[t][2 * na + nb] if (na or nb) else t
        if u in flip:
            tt ^= 15
        wa, wb = wire[a], wire[b]
        wire[u] = c.gate(SWAPPED[tt], wb, wa) if wa > wb >= 0 else c.gate(tt, wa, wb)
    res = []
    for l in out_lits:
        if l is None:
            res.append(None)
            continue
        if l[0] == CONST:
            res.append((rc.ONE if l[1] else rc.ZERO, 0) if raw else (rc.ONE if l[1] else rc.ZERO))
            continue
        neg = l[1] ^ (1 if l[0] in flip else 0)
        if raw:
            res.append((wire[l[0]], neg))
        else:
            res.append(c.NOT(wire[l[0]]) if neg else wire[l[0]])
    return res


def _decode_c(rc, c, bits, K, reduced, drop0=True):
    """The decoder of _decode_ir built directly in c from input literals (wire, neg): every indicator is a positive
    wire (input negations are absorbed into gate tables); same gates as _decode_ir."""
    if K <= 1:
        return [None] if reduced else [rc.ONE][:K]

    def lit_w(l):                       # a bare literal as an output wire
        return c.NOT(l[0]) if l[1] else l[0]

    def AND(a, b):
        t = 0b1000
        if a[1]:
            t = MOVED[t][2]
        if b[1]:
            t = MOVED[t][1]
        if a[0] > b[0] >= 0:                    # canonical order (spares rc.Circuit.gate its slow swap)
            return c.gate(SWAPPED[t], b[0], a[0])
        return c.gate(t, a[0], b[0])

    b = list(bits)
    nb = [(w, n ^ 1) for w, n in b]
    if K == 2:
        return [None if reduced else lit_w(nb[0]), lit_w(b[0])]
    if K == 3:
        return [None if reduced else AND(nb[1], nb[0]), lit_w(b[0]), lit_w(b[1])]
    w = width(K)
    h = 1 << (w - 1)
    r = K - h
    top = b[w - 1]
    if w == 2:
        return [None if (reduced and v == 0) else AND((nb, b)[(v >> 1) & 1][1], (nb, b)[v & 1][0]) for v in range(4)]
    tstar = width(r) - 1 if (reduced and drop0 and 2 <= r <= h // 2) else None
    skip0 = reduced and (r == 1 or tstar is not None)          # leaf [low == 0] not needed
    level = [nb[0], b[0]]                                      # literals, level t = 0
    keep = {0: level[0]}
    for t in range(1, w - 1):
        last = t == w - 2
        new = []
        for hi in (0, 1):
            for u, f in enumerate(level):
                if last and skip0 and hi == 0 and u == 0:
                    new.append(None)
                    continue
                new.append((AND(f, b[t] if hi else nb[t]), 0))
        level = new
        keep[t] = level[0]
    e = [None] * K
    for v in range(h):
        if v == 0 and reduced:
            continue
        e[v] = AND(level[v], nb[w - 1]) if v < r else level[v][0]
    if r == 1:
        e[h] = lit_w(top)
    else:
        for v in range(r):
            if v == 0 and tstar is not None:
                e[h] = AND(keep[tstar], top)
            else:
                e[h + v] = AND(level[v], top)
    return e


# ------------------------------------------------------------------ public API
class DigitBits(list):
    """A field's digit wires as returned by digits(); `top_exact` is False when the field was built with top_dc
    (its top bit may be wrong exactly where the decoder ignores it), which decode() needs to know."""
    top_exact = True

def _norm_modes(modes, k):
    if modes is None or isinstance(modes, str):
        return [modes] * k
    modes = list(modes)
    assert len(modes) == k
    return modes


def _field_flags(sizes, modes, drop0_pref='top_dc', eff=None):
    """Per field: (top_dc for its divider, drop0 for its reduced decoder); top_dc needs a full-range field."""
    flags = []
    eff = list(sizes) if eff is None else eff
    for pos, (K, m) in enumerate(zip(sizes, modes)):
        last = pos + 1 == len(sizes)
        full_range = eff[pos] == K
        K = eff[pos]
        tdc = (m in ('full', 'reduced')) and not last and full_range and decoder_top_dc(K)
        d0 = True
        if m == 'reduced' and tdc:
            w = width(K)
            h = 1 << (w - 1)
            r = K - h
            if 2 <= r <= h // 2:              # conflict: keep exactly one of the two savings
                if drop0_pref == 'top_dc':
                    d0 = False
                else:
                    tdc = False
        flags.append((tdc, d0))
    return flags


def build_ir(sizes, cap=None, modes='full', prune=True, drop0_pref='top_dc'):
    """IR of the digit part; returns (ir, fields, modes, flags)."""
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    n = width(cap) if cap > 1 else 0
    modes = _norm_modes(modes, len(sizes))
    eff = effective_sizes(sizes, cap)
    flags = _field_flags(sizes, modes, drop0_pref, eff)
    ir = IR(n)
    fields = _digits_ir(ir, [(i, 0) for i in range(n)], sizes, cap, [f[0] for f in flags], prune)
    return ir, fields, modes, flags, eff


GLOBAL_PRUNE_LIMIT = 1 << 18     # prefix caps (cap < prod(sizes)) up to this many indices get whole-circuit pruning


def _global_pruned(rc, c, index, sizes, cap, modes, prune):
    """cap < prod(sizes): the fields' joint values are restricted, so the whole composition (digits + decoders) is
    pruned to a fixed point exactly over every index in [0, cap)."""
    ir, fields, modes, flags, eff = build_ir(sizes, cap, modes, prune)
    outs, shape = [], []
    for k, f in enumerate(fields):
        if modes[k] is None:
            lits = list(f)
        else:
            lits = _decode_ir(ir, f, eff[k], modes[k] == 'reduced', drop0=flags[k][1])
            if modes[k] == 'reduced' and not lits:
                lits = [None]
        shape.append(len(lits))
        outs += [l if l is not None else ZERO_L for l in lits]
    ir, outs = prune_exact(ir, outs, cap)
    wires = _emit(rc, c, ir, list(index), outs)
    res, i = [], 0
    for k, n in enumerate(shape):
        f = wires[i:i + n]
        i += n
        if modes[k] == 'reduced':
            f[0] = None
        pad = (sizes[k] - eff[k]) if modes[k] is not None else (width(sizes[k]) - n)
        res.append(f + [rc.ZERO] * pad)
    return res


def digit_indicators(rc, c, index, sizes, cap=None, modes='full', prune=True):
    """Composition: index wires -> per-field indicator wire lists (mode 'full': K wires; 'reduced': K entries with
    entry 0 None; None: the field's digit bits)."""
    sizes = tuple(sizes)
    if cap is not None and cap < prod(sizes) and cap <= GLOBAL_PRUNE_LIMIT and prune:
        return _global_pruned(rc, c, index, sizes, cap, modes, prune)
    ir, fields, modes, flags, eff = build_ir(sizes, cap, modes, prune)
    raw_fields = [k for k, m in enumerate(modes) if m is not None]
    plain_fields = [k for k, m in enumerate(modes) if m is None]
    raw = _emit(rc, c, ir, list(index), [l for k in raw_fields for l in fields[k]], raw=True)
    plain = _emit(rc, c, ir, list(index), [l for k in plain_fields for l in fields[k]])
    res = [None] * len(sizes)
    i = 0
    for k in raw_fields:
        bits = raw[i:i + len(fields[k])]
        i += len(fields[k])
        e = _decode_c(rc, c, bits, eff[k], modes[k] == 'reduced', drop0=flags[k][1])
        if modes[k] == 'reduced' and not e:
            e = [None]
        res[k] = list(e) + [rc.ZERO] * (sizes[k] - eff[k])      # letters the field never takes: constant 0
    i = 0
    for k in plain_fields:
        res[k] = plain[i:i + len(fields[k])] + [rc.ZERO] * (width(sizes[k]) - len(fields[k]))
        i += len(fields[k])
    return res


def digits(rc, c, index, sizes, cap=None, decoded=None, prune=True):
    """Mixed-radix digits of the index. With decoded=None every field carries its true digit. A field flagged in
    `decoded` may have its top bit set wrongly where the decoder ignores it (top_dc); feed it only to decode()."""
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    eff = effective_sizes(sizes, cap)
    flags = [bool(decoded and decoded[p] and p + 1 < len(sizes) and eff[p] == K and decoder_top_dc(K))
             for p, K in enumerate(sizes)]
    ir = IR(len(index))
    fields = _digits_ir(ir, [(i, 0) for i in range(len(index))], sizes, cap, flags, prune)
    flat = [l for f in fields for l in f]
    wires = _emit(rc, c, ir, list(index), flat)
    res, i = [], 0
    for f, K, tdc in zip(fields, sizes, flags):
        db = DigitBits(wires[i:i + len(f)] + [rc.ZERO] * (width(K) - len(f)))
        db.top_exact = not tdc
        res.append(db)
        i += len(f)
    return res


def decode(rc, c, bits, K, reduced=False, top_exact=None):
    """One-hot indicators of a digit (positive wires; entry 0 is None when reduced). `top_exact`: whether the
    top bit of `bits` is the true digit bit; None = read it from a DigitBits list returned by digits() (plain lists
    count as exact). A reduced decoder on a top_dc field must not use the drop0 rule (the top_dc / drop0 conflict)."""
    if top_exact is None:
        top_exact = getattr(bits, 'top_exact', True)
    return _decode_c(rc, c, [(w, 0) for w in bits], K, reduced, drop0=bool(top_exact))


def digit_indicator_circuit(rc, radices, prune=True):
    """Every field reduced, full-product cap. Returns (circuit, index wires, {(p, g): wire})."""
    c = rc.Circuit()
    n = width(prod(radices))
    idx = [c.input() for _ in range(n)]
    res = digit_indicators(rc, c, idx, radices, None, 'reduced', prune)
    return c, idx, {(p, g): w for p, f in enumerate(res) for g, w in enumerate(f) if g > 0}


def _count(rc, outs_fn):
    c = rc.Circuit()
    outs = outs_fn(c)
    return c.size([w for w in outs if w is not None])


def digit_indicators_size(rc, sizes, cap=None, modes='full', prune=True):
    """Built gate count of digit_indicators (the circuit itself is built and measured)."""
    sizes = tuple(sizes)
    cap0 = prod(sizes) if cap is None else cap

    def f(c):
        idx = [c.input() for _ in range(width(cap0))]
        return [w for fl in digit_indicators(rc, c, idx, sizes, cap, modes, prune) for w in fl]
    return _count(rc, f)


def digit_indicators_size_fast(sizes, cap=None, modes='full', prune=True):
    """Gate count of digit_indicators without building the decoders (for cost scripts under a memory budget):
    the digit part is built (it is small) and each decoder contributes decode_size(K_eff). Equal to
    digit_indicators_size: a decoder's first-level gates read only its field's digit bits, which no digit-part gate
    reads in pairs, and its deeper gates read only its own gates, so the reference Circuit never merges a decoder
    gate with another gate."""
    ir, fields, md, flags, eff = build_ir(sizes, cap, modes, prune)
    n = ir.n_in
    live, st = set(), [l[0] for f in fields for l in f if l[0] >= n]
    while st:
        u = st.pop()
        if u in live:
            continue
        live.add(u)
        _, a, b = ir.gates[u - n]
        st += [x for x in (a, b) if x >= n]
    return len(live) + sum(decode_size(eff[k], md[k] == 'reduced', flags[k][1])
                           for k in range(len(sizes)) if md[k] is not None)


def digits_size(rc, sizes, cap=None, decoded=None, prune=True):
    sizes = tuple(sizes)
    cap0 = prod(sizes) if cap is None else cap

    def f(c):
        idx = [c.input() for _ in range(width(cap0))]
        return [w for fl in digits(rc, c, idx, sizes, cap, decoded, prune) for w in fl]
    return _count(rc, f)


def evaluate_all(rc, c, idx_wires, values, outputs):
    """Bit-parallel evaluation: returns, per output, an int whose bit i is the output on index values[i]."""
    full = (1 << len(values)) - 1
    val = {rc.ZERO: 0, rc.ONE: full}
    for k, w in enumerate(idx_wires):
        val[w] = sum(((v >> k) & 1) << i for i, v in enumerate(values))
    for u, nd in enumerate(c.nodes):
        if nd[0] == 'g':
            t, x, y = nd[1], val[nd[2]], val[nd[3]]
            r = 0
            if t & 1:
                r |= ~x & ~y
            if t & 2:
                r |= ~x & y
            if t & 4:
                r |= x & ~y
            if t & 8:
                r |= x & y
            val[u] = r & full
        elif nd[0] == 'not':
            val[u] = val[nd[1]] ^ full
        elif u not in val:
            val[u] = 0
    return [val[o] for o in outputs]


def expected_outputs(sizes, modes, value):
    """Reference values of the flattened digit_indicators outputs (None entries dropped) for one index."""
    md = _norm_modes(modes, len(sizes))
    exp, x = [], value
    for pos, K in enumerate(sizes):
        dgt = x % K if pos + 1 < len(sizes) else x
        x //= K
        if md[pos] is None:
            exp += [(dgt >> k) & 1 for k in range(width(K))]
        else:
            exp += [int(dgt == v) for v in range(K) if not (md[pos] == 'reduced' and v == 0)]
    return exp


def certify(rc, sizes, cap=None, modes='full', odc_path=None, odc=None, prune=True, full=True):
    """Exhaustive §5 kind-3 scan (track checkers/odc_scan.py; full mode by default: {0, 1, a, ~a, b, ~b} and every
    non-descendant existing wire w / ~w, as rules.md section 5 item 3 requires) of the composed circuit
    over every valid index in [0, cap). Also checks every output against the arithmetic definition.
    Returns a dict with 'removable' (must be 0), 'gates', 'wrong' (must be 0)."""
    if odc is None:
        import importlib.util
        spec = importlib.util.spec_from_file_location('odc_scan', odc_path)
        odc = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(odc)
    sizes = tuple(sizes)
    N = prod(sizes) if cap is None else cap
    c = rc.Circuit()
    idx = [c.input() for _ in range(width(N))]
    res = digit_indicators(rc, c, idx, sizes, cap, modes, prune)
    outs = [w for f in res for w in f if w is not None]
    vals = list(range(N))
    got = evaluate_all(rc, c, idx, vals, outs)
    exp_cols = [0] * len(outs)
    for i in vals:
        for j, e in enumerate(expected_outputs(sizes, modes, i)):
            if e:
                exp_cols[j] |= 1 << i
    wrong = sum(1 for g_, e_ in zip(got, exp_cols) if g_ != e_)
    r = odc.scan_circuit_odc(c, outs, idx, range(N), full=full)
    nots = sum(1 for u in range(len(c.nodes)) if c.nodes[u][0] == 'not')
    return {'sizes': sizes, 'cap': N, 'modes': modes, 'gates': c.size(outs), 'removable': r['total_odc_removable'],
            'wrong': wrong, 'nots_in_circuit': nots,
            'mode': r['mode'], 'other_wire': r['other_wire_replaceable_count'],
            'hits': [(x['gate'], c.nodes[x['gate']], x['replacement'])
                     for x in r['const_replaceable'] + r['input_wire_replaceable'] + r['other_wire_replaceable']
                     + r['not_absorbable']]}


# ------------------------------------------------------------------ large-size step certificate (divider lemma)
def _tpl_eval_scalar(tpl, touts, xv):
    """Template outputs (ge, r) as integers for one input value xv."""
    val = [(xv >> i) & 1 for i in range(tpl.n_in)]
    for t, a, b in tpl.gates:
        val.append((t >> (2 * val[a] + val[b])) & 1)
    o = [(_lv(val, l, 1)) for l in touts]
    return o[0], sum(bit << k for k, bit in enumerate(o[1:]))


@lru_cache(maxsize=1 << 20)
def decoded_set(x, K, reduced, drop0=True):
    """Exact set of letters the module's decoder raises on the width(K)-bit input x (any x, valid or not)."""
    if K <= 1:
        return frozenset() if reduced else frozenset([0])
    if K == 2:
        s = {x & 1} if x & 1 else ({0} if not reduced else set())
        return frozenset(s)
    if K == 3:
        b0, b1 = x & 1, (x >> 1) & 1
        s = set()
        if b0:
            s.add(1)
        if b1:
            s.add(2)
        if not reduced and not b0 and not b1:
            s.add(0)
        return frozenset(s)
    w = width(K)
    h = 1 << (w - 1)
    r = K - h
    if w == 2:
        return frozenset([x] if not (reduced and x == 0) else [])
    low, top = x & (h - 1), x >> (w - 1)
    s = set()
    if low >= r:
        s.add(low)
    elif top == 0:
        if not (reduced and low == 0):
            s.add(low)
    if r == 1:
        if top:
            s.add(h)
    else:
        if top and low < r and low != 0:
            s.add(h + low)
        if top:
            tstar = width(r) - 1 if (reduced and drop0 and 2 <= r <= h // 2) else None
            if tstar is None:
                if low == 0:
                    s.add(h)
            elif low & ((1 << (tstar + 1)) - 1) == 0:
                s.add(h)
    return frozenset(s)


def _division_steps(K, rem, tz_bound_bits, top_dc_field):
    """Replay _divide's step list for the odd part: [(j, template key, prune flag)], plus (Ko, tz, l, B)."""
    tz = (K & -K).bit_length() - 1
    Ko = K >> tz
    l = max(0, tz_bound_bits - tz)
    B = min(ceil_div(rem, 1 << tz), 1 << l)
    rcur_len, rmax, inst, first = 0, 0, [], True
    for j in range(l - 1, -1, -1):
        w_xv = rcur_len + 1
        xmax = min(2 * rmax + 1, (B - 1) >> j)
        if xmax < Ko:
            rcur_len, rmax = w_xv, xmax
            continue
        key = (Ko, w_xv, xmax, j == 0, j > 0, top_dc_field and j == 0, first)
        inst.append((j, key))
        first = False
        rcur_len, rmax = width(Ko), min(Ko - 1, xmax)
    return inst, Ko, tz, l, B


def certify_steps(sizes, cap=None, modes='full', sim_tries=32, state_limit=1 << 21, other_wire=True):
    """Mechanical part of the divider lemma at any size. For every division of the composition:
      1. Reachable step states. Starting from the first non-skipped step (input = raw prefix y in [0, xmax]), the
         encoded inputs xv of every later step are propagated exactly, each with its true value
         T(xv) = floor(D / 2^j) mod 2*Ko (checked to be a function of xv) and the least prefix y reaching it.
      2. Exactness: on every reachable xv, ge = [T >= Ko] and the encoded remainder has true value T - Ko*ge (a
         top_dc last step may differ only in the top bit, exactly where the decoder ignores it).
      3. Witnesses: for every template gate g and replacement f in {0, 1, a, ~a, b, ~b} that changes g on some
         reachable state, a reachable state of kind (a) wrong remainder that is a reachable encoding of another
         true value, (b) quotient bit 1->0, (c) quotient bit 0->1 with the raised quotient below its bound,
         (d) last step: different decoded set / digit, (f) simulated valid execution with a different final digit,
         (g) simulated valid execution with a different in-range quotient.
      4. The built digit part is the disjoint union of its step templates.
    Returns a report; 'unwitnessed', 'inexact', 'ambiguous' must be empty and 'union_exact' True."""
    import random as _random
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    md = _norm_modes(modes, len(sizes))
    eff = effective_sizes(sizes, cap)
    flags = _field_flags(sizes, md, 'top_dc', eff)
    rep = {'instances': 0, 'pairs': 0, 'kinds': {}, 'unwitnessed': [], 'inexact': [], 'ambiguous': [],
           'template_gates': 0, 'skipped_large': []}
    rnd = _random.Random(1)
    rem = cap
    for p, K in enumerate(sizes[:-1]):
        nxt = ceil_div(rem, K)
        qbits = width(nxt)
        n_wires = width(rem) if rem > 1 else 0
        if K & (K - 1) == 0:
            rem = nxt
            continue
        tdc_field = flags[p][0] and rem >= K
        mode, drop0, Kd = md[p], flags[p][1], eff[p]
        inst, Ko, tz, l, B = _division_steps(K, rem, n_wires, tdc_field)
        templates = {key: step_template(*key[:6], prune=key[6]) for _, key in inst}
        rep['template_gates'] += sum(len(templates[k][0].gates) for _, k in inst)
        if 2 * Ko > state_limit:
            rep['skipped_large'].append((p, K))
            rem = nxt
            continue
        dd = width(Ko)
        evals = {}

        def ev(key, xv):
            m_ = evals.setdefault(key, {})
            r_ = m_.get(xv)
            if r_ is None:
                r_ = m_[xv] = _tpl_eval_scalar(templates[key][0], templates[key][1], xv)
            return r_
        # ---- 1. reachable states: dict enc xv -> (true value, least prefix y)
        states = {}
        j0, key0 = inst[0]
        for y in range(key0[2] + 1):
            states[y] = (y, y)
        per_step = {}
        for idx, (j, key) in enumerate(inst):
            per_step[j] = states
            tpl, touts = templates[key]
            if j == 0:
                break
            nj = inst[idx + 1][0] if idx + 1 < len(inst) else None
            ymax_next = (B - 1) >> (j - 1)
            nxt_states = {}
            for xv, (tv, y) in states.items():
                g_, r_ = ev(key, xv)
                rt = tv - Ko * int(tv >= Ko)
                for b in (0, 1):
                    y2 = 2 * y + b
                    if y2 > ymax_next:
                        continue
                    e2 = (r_ << 1) | b
                    t2 = (rt << 1) | b
                    old = nxt_states.get(e2)
                    if old is None:
                        nxt_states[e2] = (t2, y2)
                    else:
                        if old[0] != t2:
                            rep['ambiguous'].append((p, j - 1, e2))
                        if y2 < old[1]:
                            nxt_states[e2] = (t2, y2)
            states = nxt_states
        # remainder encodings reachable after each step j, with true values
        rem_enc = {}
        for (j, key) in inst:
            tpl, touts = templates[key]
            m_ = {}
            for xv, (tv, y) in per_step[j].items():
                g_, r_ = ev(key, xv)
                gt = int(tv >= Ko)
                rt = tv - Ko * gt
                ok = g_ == gt and r_ == rt
                if not ok and key[5]:
                    ok = (g_ == gt == 0 and r_ == rt + (1 << (dd - 1)) and (tv % (1 << (dd - 1))) >= Ko - (1 << (dd - 1)))
                if not ok and j > 0:
                    ok = g_ == gt and r_ % (1 << (dd - 1)) == rt % (1 << (dd - 1))   # small_m encoding, checked next
                if not ok:
                    rep['inexact'].append((p, j, xv, tv, g_, r_))
                m_.setdefault(r_, set()).add(rt)
            rem_enc[j] = m_

        def run_rest(r_enc, j_from, c_bits):
            r_, qlow = r_enc, 0
            for (jj, key) in inst:
                if jj >= j_from:
                    continue
                xv_ = (r_ << 1) | ((c_bits >> jj) & 1)
                g_, r_ = ev(key, xv_)
                qlow |= g_ << jj
            return r_, qlow

        def out_of(final_r, lo):
            d_ = lo | (final_r << tz)
            if mode is None:
                return ('bits', d_)
            return decoded_set(d_, Kd, mode == 'reduced', drop0)

        done_keys = {}
        for (j, key) in inst:
            rep['instances'] += 1
            tpl, touts = templates[key]
            st = sorted(per_step[j].items())
            S = len(st)
            full = (1 << S) - 1
            sig = (key, S, hash(tuple(xv for xv, _ in st)))
            if sig not in done_keys:
                ivec = [0] * tpl.n_in
                for pos, (xv, _) in enumerate(st):
                    bit = 1 << pos
                    for i in range(tpl.n_in):
                        if (xv >> i) & 1:
                            ivec[i] |= bit
                val = _eval(tpl, ivec, full)
                o1 = [_lv(val, l_, full) for l_ in touts]
                pairs = []
                n = tpl.n_in
                for k in range(len(tpl.gates)):
                    u = n + k
                    t, a, b = tpl.gates[k]
                    for cand in (ZERO_L, ONE_L, (a, 0), (a, 1), (b, 0), (b, 1)):
                        newv = _lv(val, cand, full)
                        if newv == val[u]:
                            continue
                        v2 = val[:u] + [newv]
                        for t2, a2, b2 in tpl.gates[k + 1:]:
                            x, y_ = v2[a2], v2[b2]
                            r_ = 0
                            if t2 & 2:
                                r_ |= ~x & y_
                            if t2 & 4:
                                r_ |= x & ~y_
                            if t2 & 8:
                                r_ |= x & y_
                            v2.append(r_ & full)
                        pairs.append((u, cand, [_lv(v2, l_, full) for l_ in touts]))
                done_keys[sig] = (o1, pairs, val)
            o1, pairs, val = done_keys[sig]
            def classify(pos, o2):
                """Kind of witness at state position pos for replaced outputs o2 (None if none found)."""
                xv, (tv, y) = st[pos]
                ge1, ge2 = (o1[0] >> pos) & 1, (o2[0] >> pos) & 1
                r1 = sum(((o1[i + 1] >> pos) & 1) << i for i in range(len(o1) - 1))
                r2 = sum(((o2[i + 1] >> pos) & 1) << i for i in range(len(o2) - 1))
                rt = tv - Ko * int(tv >= Ko)
                D0 = y << j
                if r1 != r2:
                    if j == 0:
                        los = range(min(1 << tz, rem - (D0 << tz)))
                        if any(out_of(r1, lo) != out_of(r2, lo) for lo in los):
                            return 'd'
                    elif r2 in rem_enc[j] and rem_enc[j][r2] != {rt}:
                        return 'a'
                    cmax = min((1 << j) - 1, B - 1 - D0)
                    for cb in [0, cmax] + [rnd.randint(0, cmax) for _ in range(sim_tries)]:
                        D_odd = D0 + cb
                        Q = D_odd // Ko
                        f1, q1 = run_rest(r1, j, cb)
                        f2, q2 = run_rest(r2, j, cb)
                        los = range(min(1 << tz, rem - (D_odd << tz)))
                        if f1 != f2 and any(out_of(f1, lo) != out_of(f2, lo) for lo in los):
                            return 'f'
                        Q2 = ((Q >> (j + 1)) << (j + 1)) | (ge2 << j) | q2
                        if Q2 != Q and Q2 < nxt and len(los) > 0:
                            return 'g'
                    return None
                if ge1 != ge2 and j < qbits:
                    if ge1 == 1:
                        return 'b'
                    if D0 // Ko + (1 << j) < nxt:
                        return 'c'
                return None

            def first_witness(mask, o2, limit=1 << 30):
                tried = 0
                while mask and tried < limit:
                    low_bit = mask & -mask
                    pos = low_bit.bit_length() - 1
                    mask ^= low_bit
                    tried += 1
                    k_ = classify(pos, o2)
                    if k_:
                        return k_, pos
                return None, None

            for (u, cand, o2) in pairs:
                rep['pairs'] += 1
                diff = 0
                for x1, x2 in zip(o1, o2):
                    diff |= x1 ^ x2
                kind, _ = first_witness(diff, o2)
                if kind is None:
                    rep['unwitnessed'].append({'field': p, 'K': K, 'j': j, 'key': key, 'gate': u, 'cand': cand})
                else:
                    rep['kinds'][kind] = rep['kinds'].get(kind, 0) + 1
            if other_wire:
                # g <- w / ~w for every state-determined wire w: the template's inputs and non-descendant gates, and
                # the previous step's wires that are functions of its output remainder (= s >> 1).
                n = tpl.n_in
                ng = len(tpl.gates)
                cons = [[] for _ in range(n + ng)]
                for k2, (t2, a2, b2) in enumerate(tpl.gates):
                    cons[a2].append(n + k2)
                    cons[b2].append(n + k2)
                cands = [('in', i, val[i]) for i in range(n)] + [('g', n + k2, val[n + k2]) for k2 in range(ng)]
                ii = [x for x, (jj, _) in enumerate(inst) if jj == j][0]
                if ii > 0:
                    jp, keyp = inst[ii - 1]
                    tplp, toutp = templates[keyp]
                    stp = per_step[jp]
                    nvals = {}
                    for xvp in stp:
                        vv = [(xvp >> i) & 1 for i in range(tplp.n_in)]
                        for t2, a2, b2 in tplp.gates:
                            vv.append((t2 >> (2 * vv[a2] + vv[b2])) & 1)
                        rout = sum(_lv(vv, l_, 1) << i for i, l_ in enumerate(toutp[1:]))
                        for wi in range(tplp.n_in + len(tplp.gates)):
                            m_ = nvals.setdefault(wi, {})
                            if m_.get(rout, vv[wi]) != vv[wi]:
                                m_[rout] = None
                            elif rout not in m_:
                                m_[rout] = vv[wi]
                    for wi, m_ in nvals.items():
                        if any(v is None for v in m_.values()):
                            continue
                        vec = 0
                        for pos, (xv, _) in enumerate(st):
                            if m_.get(xv >> 1, 0):
                                vec |= 1 << pos
                        cands.append(('prev', wi, vec))
                for k in range(ng):
                    u = n + k
                    desc, stack = set(), [u]
                    while stack:
                        x_ = stack.pop()
                        for y_ in cons[x_]:
                            if y_ not in desc:
                                desc.add(y_)
                                stack.append(y_)
                    # outputs under the flip g <- ~g
                    v2 = val[:u] + [val[u] ^ full]
                    for t2, a2, b2 in tpl.gates[k + 1:]:
                        x, y_ = v2[a2], v2[b2]
                        r_ = 0
                        if t2 & 2:
                            r_ |= ~x & y_
                        if t2 & 4:
                            r_ |= x & ~y_
                        if t2 & 8:
                            r_ |= x & y_
                        v2.append(r_ & full)
                    of = [_lv(v2, l_, full) for l_ in touts]
                    chg = 0
                    for x1, x2 in zip(o1, of):
                        chg |= x1 ^ x2
                    memo = {}

                    def witnessed_in(mask):
                        m2 = mask & chg
                        tried = 0
                        while m2 and tried < (1 << 30):
                            lb = m2 & -m2
                            pos = lb.bit_length() - 1
                            m2 ^= lb
                            tried += 1
                            if pos not in memo:
                                memo[pos] = classify(pos, of)
                            if memo[pos]:
                                return True
                        return False
                    for (kindw, wid, wv) in cands:
                        if kindw == 'g' and (wid == u or wid in desc):
                            continue
                        dv = wv ^ val[u]
                        for neg, mask in ((0, dv), (1, dv ^ full)):
                            rep['other_pairs'] = rep.get('other_pairs', 0) + 1
                            if not witnessed_in(mask):
                                rep.setdefault('other_unwitnessed', []).append(
                                    {'field': p, 'K': K, 'j': j, 'key': key, 'gate': u, 'wire': (kindw, wid), 'neg': neg})
        rem = nxt
    ir, fields, _, _, _ = build_ir(sizes, cap, modes)
    need = set()
    stack = [l_[0] for f in fields for l_ in f if l_[0] >= ir.n_in]
    while stack:
        u = stack.pop()
        if u in need:
            continue
        need.add(u)
        _, a, b = ir.gates[u - ir.n_in]
        stack += [x for x in (a, b) if x >= ir.n_in]
    rep['digit_gates_built'] = len(need)
    rep['union_exact'] = len(need) == rep['template_gates']
    return rep


def certify_classes(sizes, cap=None, modes='full', per_class=12, n_classes=6, seed=7):
    """Other-wire candidates from anywhere in the digit part (all divisions) at the emitted
    parameters. Valid executions are generated inside whole-class flip-witness classes:
      * decoder gates of field p: classes {d_p = x}, x in [h, K_eff) (contained in E_g for every decoder gate, E1);
      * divider gates (division p, step j): classes {step-j state = s} for states s whose flip witness is of a
        class-wide kind (a) or (b) (D3).
    A candidate wire w (any non-descendant digit-part wire) that takes both values inside such a class is settled by
    Lemma R1. Returns the candidates that are constant on every sampled class ('flagged'); these must be covered by
    E.4 (alpha: the field's digit bits) or by certify_steps (state-determined wires), or analysed exactly."""
    import random as _random
    rnd = _random.Random(seed)
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    assert cap == prod(sizes), 'certify_classes assumes the full-product cap'
    md = _norm_modes(modes, len(sizes))
    ir, fields, _, flags, eff = build_ir(sizes, cap, modes)
    n = ir.n_in
    M = [prod(sizes[:q]) for q in range(len(sizes))]
    nw = n + len(ir.gates)
    # consumers and descendants
    cons = [[] for _ in range(nw)]
    for k, (t, a, b) in enumerate(ir.gates):
        cons[a].append(n + k)
        if b != a:
            cons[b].append(n + k)
    live = set()
    stack = [l[0] for f in fields for l in f if l[0] >= 0]
    while stack:
        u = stack.pop()
        if u in live:
            continue
        live.add(u)
        if u >= n:
            _, a, b = ir.gates[u - n]
            stack += [a, b]
    live_gates = sorted(u for u in live if u >= n)

    def rand_index_with(p, digit):
        ds = [rnd.randrange(K) for K in sizes]
        ds[p] = digit
        return sum(d * m for d, m in zip(ds, M))

    def eval_on(idxs):
        full = (1 << len(idxs)) - 1
        ivec = [sum(((i >> k) & 1) << e for e, i in enumerate(idxs)) for k in range(n)]
        return _eval(ir, ivec, full), full

    rep = {'decoder_flagged': {}, 'divider_flagged': {}, 'classes': 0, 'executions': 0}
    # ---- decoder gates: classes d_p = x with x in [h, K_eff)
    for p, (K, m) in enumerate(zip(sizes, md)):
        if m is None or eff[p] < 5:
            continue
        Ke = eff[p]
        h = 1 << (width(Ke) - 1)
        xs = sorted({rnd.randrange(h, Ke) for _ in range(n_classes)})
        idxs = [rand_index_with(p, x) for x in xs for _ in range(per_class)]
        val, full = eval_on(idxs)
        rep['classes'] += len(xs)
        rep['executions'] += len(idxs)
        flagged = []
        for u in sorted(live):
            v = val[u]
            varies = False
            for c in range(len(xs)):
                seg = (v >> (c * per_class)) & ((1 << per_class) - 1)
                if seg not in (0, (1 << per_class) - 1):
                    varies = True
                    break
            if not varies:
                flagged.append(u)
        own_bits = {l[0] for l in fields[p] if l[0] >= 0}
        rep['decoder_flagged'][p] = {'flagged': len(flagged), 'own_digit_bits': len([u for u in flagged if u in own_bits]),
                                     'other': [u for u in flagged if u not in own_bits]}
    # ---- divider gates: classes {state of division p, step j = s}
    rem = cap
    for p, K in enumerate(sizes[:-1]):
        nxt = ceil_div(rem, K)
        n_wires = width(rem) if rem > 1 else 0
        if K & (K - 1) == 0:
            rem = nxt
            continue
        tdc = flags[p][0] and rem >= K
        inst, Ko, tz, l, B = _division_steps(K, rem, n_wires, tdc)
        rep['divider_flagged'][p] = {}
        for (j, key) in inst:
            # random valid prefixes at step j; the class of an execution is its step-j state
            ymax = (B - 1) >> j
            ys = sorted({rnd.randrange(0, ymax + 1) for _ in range(n_classes)})
            idxs = []
            for y in ys:
                for _ in range(per_class):
                    cmax = min((1 << j) - 1, B - 1 - (y << j))
                    Dodd = (y << j) + rnd.randint(0, cmax)
                    lo = rnd.randrange(1 << tz) if tz else 0
                    Dp = lo + (Dodd << tz)
                    if Dp >= rem:
                        Dp = Dodd << tz
                    low = rnd.randrange(M[p]) if M[p] > 1 else 0
                    idxs.append(low + M[p] * Dp)
            val, full = eval_on(idxs)
            rep['classes'] += len(ys)
            rep['executions'] += len(idxs)
            flagged = []
            for u in sorted(live):
                v = val[u]
                if all(((v >> (c * per_class)) & ((1 << per_class) - 1)) in (0, (1 << per_class) - 1)
                       for c in range(len(ys))):
                    flagged.append(u)
            rep['divider_flagged'][p][j] = len(flagged)
        rem = nxt
    return rep


def certify_sampled(sizes, cap=None, modes='full', n_random=1024, seed=11, extra=None, max_rounds=4):
    """Sampled FULL-mode scan of the digit part at the emitted parameters, with exact observability.
    For every live digit-part gate g and every candidate f among {0, 1, own inputs, every non-descendant digit-part
    wire, negated or not}, find a sampled valid execution where f differs from g AND flipping g changes some output.
    Output change is decided exactly: a plain field changes iff its bits change; a decoded field changes iff its
    decoded set changes (Lemma E0, decoded_set). Every witness is a concrete valid execution, so 'unresolved' = []
    certifies these pairs. Pairs not witnessed on the random sample are retried on fresh executions that share the
    gate's observable executions' digits except one field (max_rounds)."""
    import random as _random
    rnd = _random.Random(seed)
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    md = _norm_modes(modes, len(sizes))
    ir, fields, _, flags, eff = build_ir(sizes, cap, modes)
    n = ir.n_in
    nw = n + len(ir.gates)
    cons = [[] for _ in range(nw)]
    for k, (t, a, b) in enumerate(ir.gates):
        cons[a].append(n + k)
        if b != a:
            cons[b].append(n + k)
    live = set()
    stack = [l[0] for f in fields for l in f if l[0] >= 0]
    while stack:
        u = stack.pop()
        if u in live:
            continue
        live.add(u)
        if u >= n:
            _, a, b = ir.gates[u - n]
            stack += [a, b]
    gates = sorted(u for u in live if u >= n)
    wires = sorted(live)
    out_lits = [list(f) for f in fields]

    def sample(k):
        return [rnd.randrange(cap) for _ in range(k)]

    def evaluate(idxs):
        full = (1 << len(idxs)) - 1
        ivec = [sum(((i >> b) & 1) << e for e, i in enumerate(idxs)) for b in range(n)]
        return _eval(ir, ivec, full), full

    def field_vals(val, full, p):
        return [_lv(val, l, full) for l in out_lits[p]]

    def obs_mask(val, full, idxs, u):
        """Executions (bitmask) on which flipping gate u changes some output."""
        chg = {u: val[u] ^ full}
        import heapq
        heap = list(cons[u])
        heapq.heapify(heap)
        seen = set()
        while heap:
            x = heapq.heappop(heap)
            if x in seen:
                continue
            seen.add(x)
            t2, a2, b2 = ir.gates[x - n]
            xa, xb = chg.get(a2, val[a2]), chg.get(b2, val[b2])
            r_ = 0
            if t2 & 2:
                r_ |= ~xa & xb
            if t2 & 4:
                r_ |= xa & ~xb
            if t2 & 8:
                r_ |= xa & xb
            r_ &= full
            if r_ != val[x]:
                chg[x] = r_
                for y in cons[x]:
                    heapq.heappush(heap, y)
        obs = 0
        for p, f in enumerate(out_lits):
            before = [_lv(val, l, full) for l in f]
            after = [_lv(chg, l, full) if l[0] in chg else _lv(val, l, full) for l in f]
            diff = 0
            for x1, x2 in zip(before, after):
                diff |= x1 ^ x2
            if not diff:
                continue
            if md[p] is None:
                obs |= diff
                continue
            m_ = diff
            while m_:
                lb = m_ & -m_
                e = lb.bit_length() - 1
                m_ ^= lb
                x1 = sum(((v >> e) & 1) << k for k, v in enumerate(before))
                x2 = sum(((v >> e) & 1) << k for k, v in enumerate(after))
                if decoded_set(x1, eff[p], md[p] == 'reduced', flags[p][1]) != \
                        decoded_set(x2, eff[p], md[p] == 'reduced', flags[p][1]):
                    obs |= lb
        return obs

    def desc_of(u):
        d, st = set(), [u]
        while st:
            x = st.pop()
            for y in cons[x]:
                if y not in d:
                    d.add(y)
                    st.append(y)
        return d

    idxs = sample(n_random) + list(extra or []) + [0, cap - 1]
    pending = {}
    rep = {'gates': len(gates), 'wires': len(wires), 'pairs': 0, 'rounds': 0, 'unresolved': [], 'samples': 0}
    for rnd_i in range(max_rounds):
        val, full = evaluate(idxs)
        rep['samples'] += len(idxs)
        todo = gates if rnd_i == 0 else sorted(pending)
        new_pending = {}
        for u in todo:
            obs = obs_mask(val, full, idxs, u)
            gv = val[u]
            d = desc_of(u)
            _, a, b = ir.gates[u - n]
            cands = [('c0', 0), ('c1', full)] + [('w', w_) for w_ in wires if w_ != u and w_ not in d]
            left = []
            for name, w_ in cands:
                if rnd_i > 0 and (u, name, w_) not in pending.get(u, set()):
                    continue
                wv = w_ if name != 'w' else val[w_]
                dv = wv ^ gv
                for neg in ((0,) if name != 'w' else (0, 1)):
                    if rnd_i == 0:
                        rep['pairs'] += 1
                    m_ = (dv if neg == 0 else dv ^ full) & obs
                    if not m_:
                        left.append((u, name, w_, neg))
            if left:
                new_pending[u] = {(x[0], x[1], x[2]) for x in left}
                new_pending.setdefault('detail_' + str(u), left)
        pending = {k: v for k, v in new_pending.items() if not str(k).startswith('detail_')}
        details = [x for k, v in new_pending.items() if str(k).startswith('detail_') for x in v]
        rep['rounds'] = rnd_i + 1
        if not pending:
            break
        # targeted resampling: fresh random executions plus perturbations of the current sample's indices
        idxs = sample(n_random << (rnd_i + 1)) + [min(cap - 1, i ^ (1 << rnd.randrange(max(1, n)))) for i in idxs[:n_random]]
    rep['unresolved'] = details if pending else []
    return rep


def certify_sampled_decoders(sizes, cap=None, modes='full', n_x=64, per_x=8, seed=13, extra_x=None, _round=0):
    """Decoder gates of every decoded field p against every digit-part wire w , at the
    emitted parameters. Executions: n_x sampled digit values x of field p (random plus boundaries), per_x executions
    each with random other fields. Decoder gate values and flip observability are computed exactly on the sampled x
    (the decoder input is the field's actual bits, top_dc included). A pair (g, w) is witnessed if w takes both values
    within some class {d_p = x} with x observable for g (Lemma R1), or if w is constant on such classes and differs
    from g on one observable x and agrees on another (Lemma R0). Every witness is a concrete valid execution."""
    import random as _random
    rnd = _random.Random(seed)
    sizes = tuple(sizes)
    cap = prod(sizes) if cap is None else cap
    assert cap == prod(sizes)
    md = _norm_modes(modes, len(sizes))
    ir, fields, _, flags, eff = build_ir(sizes, cap, modes)
    n = ir.n_in
    M = [prod(sizes[:q]) for q in range(len(sizes))]
    live = set()
    stack = [l[0] for f in fields for l in f if l[0] >= 0]
    while stack:
        u = stack.pop()
        if u in live:
            continue
        live.add(u)
        if u >= n:
            _, a, b = ir.gates[u - n]
            stack += [a, b]
    cands = sorted(live)
    rep = {'fields': {}}
    for p, (K, m) in enumerate(zip(sizes, md)):
        if m is None:
            continue
        Ke = eff[p]
        if Ke < 3:
            continue
        w_ = width(Ke)
        h = 1 << (w_ - 1)
        r = Ke - h
        base = {0, 1, 2, max(0, r - 1), r, max(0, h - 1), h, Ke - 1, h // 2, min(Ke - 1, h + 1)}
        xs = sorted(set(range(Ke)) if Ke <= 1024 else
                    ({x for x in base if 0 <= x < Ke} | {rnd.randrange(Ke) for _ in range(n_x)}
                     | set((extra_x or {}).get(p, ()))))
        X = len(xs)
        idxs = []
        for x in xs:
            for _ in range(per_x):
                ds = [rnd.randrange(Kq) for Kq in sizes]
                ds[p] = x
                idxs.append(sum(d * mm for d, mm in zip(ds, M)))
        full = (1 << len(idxs)) - 1
        ivec = [sum(((i >> b) & 1) << e for e, i in enumerate(idxs)) for b in range(n)]
        val = _eval(ir, ivec, full)
        # decoder on the actual inputs of EVERY execution (with top_dc the input for d in [r, h) is d or d + h,
        # depending on the next quotient's parity, so it is not a function of the class)
        bitsx = [_lv(val, l, full) for l in fields[p]]
        dir_ = IR(len(fields[p]))
        lab = {}
        e = _decode_ir(dir_, [(i, 0) for i in range(len(fields[p]))], Ke, m == 'reduced', drop0=flags[p][1], labels=lab)
        outs = [l for l in e if l is not None]
        fx = full
        dval = _eval(dir_, bitsx, fx)
        nd = dir_.n_in
        dcons = [[] for _ in range(nd + len(dir_.gates))]
        for k2, (t2, a2, b2) in enumerate(dir_.gates):
            dcons[a2].append(nd + k2)
            dcons[b2].append(nd + k2)
        out_refs = {l[0] for l in outs}
        sigs = {}
        import heapq
        for k in range(len(dir_.gates)):
            u = nd + k
            chg = {u: dval[u] ^ fx}
            heap = list(dcons[u])
            heapq.heapify(heap)
            seen = set()
            while heap:
                x_ = heapq.heappop(heap)
                if x_ in seen:
                    continue
                seen.add(x_)
                t2, a2, b2 = dir_.gates[x_ - nd]
                xa, xb = chg.get(a2, dval[a2]), chg.get(b2, dval[b2])
                r_ = 0
                if t2 & 2:
                    r_ |= ~xa & xb
                if t2 & 4:
                    r_ |= xa & ~xb
                if t2 & 8:
                    r_ |= xa & xb
                r_ &= fx
                if r_ != dval[x_]:
                    chg[x_] = r_
                    for y in dcons[x_]:
                        heapq.heappush(heap, y)
            obs = 0
            for x_, nv in chg.items():
                if x_ in out_refs:
                    obs |= nv ^ dval[x_]
            sigs.setdefault((obs, dval[u]), []).append(u)
        unres = []
        no_obs = [us for (o, g), us in sigs.items() if o == 0]
        # candidates: every live digit-part wire, and every wire of this decoder (gates; its inputs are digit wires)
        dec_wires = list(range(nd, nd + len(dir_.gates)))

        _dd = {}

        def ddesc(u):
            if u in _dd:
                return _dd[u]
            d_, st = set(), [u]
            while st:
                x_ = st.pop()
                for y in dcons[x_]:
                    if y not in d_:
                        d_.add(y)
                        st.append(y)
            _dd[u] = d_
            return d_
        if Ke > 1024:
            dec_wires = []          # decoder-internal pairs: Lemma E3 (proof) + exhaustive decoder scans
        for (O, G), us in sigs.items():
            if O == 0:
                continue
            for src, wv, vec in [('digit', wv, val[wv]) for wv in cands] + [('dec', wv, dval[wv]) for wv in dec_wires]:
                dv = vec ^ G
                okw = (dv & O) != 0
                okn = ((dv ^ fx) & O) != 0
                if okw and okn:
                    continue
                if src == 'dec':
                    real = [u for u in us if u != wv and wv not in ddesc(u)]
                    if not real:
                        continue
                    unres.append((real[0], len(real), ('dec', wv), okw, okn, lab.get(real[0]), lab.get(wv)))
                else:
                    unres.append((us[0], len(us), wv, okw, okn))
        rep['fields'][p] = {'K': Ke, 'x_classes': X, 'executions': len(idxs), 'decoder_gates': len(dir_.gates),
                            'signatures': len(sigs), 'not_observed_on_sample': sum(len(u) for u in no_obs),
                            'candidates': len(cands), 'unresolved': unres[:20], 'n_unresolved': len(unres),
                            'unresolved_all': unres,
                            '_unres_w': sorted({u_[2] for u_ in unres if not isinstance(u_[2], tuple)})}
    if _round < 4 and any(d['n_unresolved'] for d in rep['fields'].values()):
        # targeted round: digit values where each unresolved candidate wire takes value 1 and value 0
        extra = {}
        for p, d in rep['fields'].items():
            if not d['n_unresolved']:
                continue
            Ke = d['K']
            found = {wv: [[], []] for wv in d['_unres_w']}
            for start in range(0, Ke, 1 << 14):
                xs_ = list(range(start, min(Ke, start + (1 << 14))))
                ids = []
                for x in xs_:
                    ds = [rnd.randrange(Kq) for Kq in sizes]
                    ds[p] = x
                    ids.append(sum(dd * mm for dd, mm in zip(ds, M)))
                fl = (1 << len(ids)) - 1
                iv = [sum(((i >> b) & 1) << e for e, i in enumerate(ids)) for b in range(n)]
                vv = _eval(ir, iv, fl)
                for wv, (ones, zeros) in found.items():
                    m1, m0 = vv[wv], vv[wv] ^ fl
                    while m1 and len(ones) < 4:
                        lb = m1 & -m1
                        ones.append(xs_[lb.bit_length() - 1])
                        m1 ^= lb
                    while m0 and len(zeros) < 4:
                        lb = m0 & -m0
                        zeros.append(xs_[lb.bit_length() - 1])
                        m0 ^= lb
                if all(len(o) >= 4 and len(z) >= 4 for o, z in found.values()):
                    break
            # decoder-internal pairs: digits where the gate or the candidate is 1 (from their labels)
            def ones_of(lb, k=3):
                if lb is None:
                    return []
                if lb[0] == 'out':
                    return [lb[1]] if lb[1] < Ke else []
                u_, t_ = lb[1], lb[2]
                per = 1 << (t_ + 1)
                cnt = (Ke - 1 - u_) // per + 1 if u_ < Ke else 0
                return [u_ + per * rnd.randrange(cnt) for _ in range(k)] if cnt > 0 else []
            dec_x = set()
            for u_ in rep['fields'][p]['unresolved_all']:
                if isinstance(u_[2], tuple):
                    for lb in (u_[5], u_[6]):
                        for x in ones_of(lb):
                            dec_x.add(x)
                            # neighbours differing in one low bit make 'g = 1, w = 0' style witnesses
                            for bit in range(4):
                                if (x ^ (1 << bit)) < Ke:
                                    dec_x.add(x ^ (1 << bit))
            extra[p] = sorted({x for o, z in found.values() for x in o + z} | dec_x | set((extra_x or {}).get(p, ())))
        for p, xs_old in (extra_x or {}).items():
            extra.setdefault(p, list(xs_old))
        rep2 = certify_sampled_decoders(sizes, cap, modes, n_x, per_x * 2, seed + 101 * (_round + 1), extra_x=extra,
                                        _round=_round + 1)
        rep2.setdefault('rounds', [])
        rep2['rounds'] = [{p: d['n_unresolved'] for p, d in rep['fields'].items()}] + rep2['rounds']
        return rep2
    return rep
