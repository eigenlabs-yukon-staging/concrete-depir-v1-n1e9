"""Cost script (rules.md revision 6.4): compacted finite differences, a split full download, and direct sums.

Standard library only, exact integers, deterministic.  Two scheme families, each evaluated exactly as in proof.md:

Part I  -- compacted finite differences with 4 KiB records, native points (m, D) in
  {(10, 5), (11, 5), (12, 5), (13, 5), (15, 7)}.
  Parameters: m, odd D with 3 <= D <= m/2, k = w = 32768 copies.  r = (D - 1)/2, V(m, r) = sum_{s <= r} C(m, s),
  N_H = #{y in {0,1}^m : |y| >= D}.
    n0 = w C(m, D);  per server (identical): S = w N_H, R = B = V(m, r), U = w V(m, r), GA = GA(m, D)
    (procedure-defined: cf_build_answer), GP = w Z(m, D), Cq = m, Ca = w V(m, r);
    client: GQ = Q(m, D) (procedure-defined, build_query, the starter's query circuit),
    GR = sum_{s=2..r} C(m, s) + 2 H(m, D) + 2 (V(m, r) - 1) + w (4 V(m, r) - 1) + 3 (w - 1),
    H(m, D) procedure-defined (cf_build_heavy);  perfect correctness and privacy.

Part II -- split full download, native points n0 in {760531456 (lam 15), 265079296 (lam 14)}.
  Parameters: n0, lam with lam >= 2, n0 > 2^lam, rho := n0 - (R - 1) 2^lam >= 2, R := ceil(n0 / 2^lam).
    server 1: S = ceil(n0/2), server 2: S = floor(n0/2);  R_j = B_j = ceil(S_j / w), U_j = S_j, G_A = G_P = C_q = 0,
    C_a = S_j;  client: G_Q = 0, G_R = Dec(lam) + (R - 1)(2^(lam+1) - 1) + (2 rho - 1) + 3 (R - 1),
    Dec(1) = 0, Dec(k) = 2^k + Dec(ceil(k/2)) + Dec(floor(k/2));  perfect correctness and privacy.

Part III -- nominated direct sums at n = 10^9 (rules section 5.3):
    (cm15D7, 4, cm13D5, 4) [headline, S <= 4n], (cm11D5, 13, cm12D5, 31) [S <= 4n],
    (cm10D5, 89, sd_n265079296_l14, 1) [S <= 2n], (cm10D5, 29, sd_n760531456_l15, 1) [S <= n].

Modes (stdin JSON): small_case_test, large_case_test_cfd, size.
The address and heaviness circuits are built from an exactly pruned one-read template, instantiated for every read
with functional hashing, and pruned exactly again; columns are kept implicitly (translations of template columns,
CFTranslatedColumns) so that m = 15 fits in memory.
"""

from itertools import combinations
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§I.4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:                  # reduce to a function of one wire
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §I.4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md §I.4.3: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§I.4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j
    (x, y in [0, mask]).  One closed form per truth table (bit 2X + Y of `table` is f(X, Y))."""
    if table == 8:
        return x & y
    if table == 14:
        return x | y
    if table == 6:
        return x ^ y
    if table == 9:
        return (x ^ y) ^ mask
    if table == 4:
        return x & (y ^ mask)
    if table == 2:
        return (x ^ mask) & y
    if table == 1:
        return (x | y) ^ mask
    if table == 7:
        return (x & y) ^ mask
    if table == 11:
        return (x ^ mask) | y
    if table == 13:
        return x | (y ^ mask)
    if table == 12:
        return x
    if table == 10:
        return y
    if table == 3:
        return x ^ mask
    if table == 5:
        return y ^ mask
    if table == 0:
        return 0
    return mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# covers 100% of construction lines/branches of build_unrank used across all 31 listed points, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary high-degree / listed-scale functional checks (not claimed for rules §8.5 branch coverage).
REGIME_CASES = [(16, 5), (18, 9), (20, 7), (23, 5), (27, 11), (40, 17), (46, 13), (65, 29), (74, 25)]


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §I.4.3
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `PARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = PARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md §I.4.3 on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `PARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` exhaustively cover 100% of rule-level tags, source lines, and Python
    bytecode instructions in `build_unrank`/`build_query` used across all listed points (no branch
    coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (205 to 239 deduplicated deterministic (s, z)
    inputs per case, 143,832 output-wire checks total).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked

# ----------------------------------------------------------------------------- the cost theorem (§I.5)
# The listed instances of Part I.  The query circuit (build_query) is the starter's; PARAMS drives its coverage
# report.
PARAMS = [(10, 5), (11, 5), (12, 5), (13, 5), (15, 7)]


# ============================================================================= Part I: compacted storage (new)
# Literals: (wire, pol), pol = 1 the wire, pol = 0 its negation; constants (ONE, 1) and (ZERO, 1).
CL1, CL0 = (ONE, 1), (ZERO, 1)


def cf_is_const(p):
    return p[0] in (ZERO, ONE)


def cf_cval(p):
    return (1 if p[0] == ONE else 0) ^ (1 - p[1])


def cf_neg(p):
    if cf_is_const(p):
        return CL0 if cf_cval(p) else CL1
    return (p[0], 1 - p[1])


def cf_lg(c, table, p, q):
    """Two-input function `table` (bit 2X + Y is f(X, Y)) of literals p, q as one gate of c; literal polarities are
    absorbed into the truth table, constants and degenerate tables fold (Circuit.gate).  A negated wire comes back
    as a negative literal, never as a NOT gate."""
    t = 0
    for x in (0, 1):
        for y in (0, 1):
            X = x if p[1] else 1 - x
            Y = y if q[1] else 1 - y
            if (table >> (2 * X + Y)) & 1:
                t |= 1 << (2 * x + y)
    u = c.gate(t, p[0], q[0])
    if u in (ZERO, ONE):
        return (u, 1)
    nd = c.nodes[u]
    if nd[0] == "not":
        return (nd[1], 0)
    return (u, 1)


class CFHash:
    """Builder over the m query bits with functional hashing: every wire's value on all 2^m queries is kept as a
    bit-sliced column, and a new gate whose column equals (or complements) the column of a constant or an existing
    wire is not built; that literal is returned instead."""

    def __init__(self, m):
        self.m = m
        self.mask = (1 << (1 << m)) - 1
        self.c = Circuit()
        self.col = {ZERO: 0, ONE: self.mask}
        self.by = {}
        self.q = []
        for p in range(m):
            u = self.c.input()
            t = cf_input_column(m, p)
            self.col[u] = t
            self._put(t, (u, 1))
            self.q.append((u, 1))

    def _put(self, t, r):
        """Register literal r with column t under the canonical key min(t, NOT t) (one key per wire)."""
        k = t ^ self.mask
        if t <= k:
            self.by[t] = r
        else:
            self.by[k] = cf_neg(r)

    def _find(self, t):
        """The registered literal whose column is t, or None."""
        k = t ^ self.mask
        if t <= k:
            return self.by.get(t)
        r = self.by.get(k)
        return None if r is None else cf_neg(r)

    def lcol(self, p):
        t = self.col[p[0]]
        return t if p[1] else t ^ self.mask

    def lg(self, table, p, q):
        t = _slice(table, self.lcol(p), self.lcol(q), self.mask)
        if t == 0:
            return CL0
        if t == self.mask:
            return CL1
        hit = self._find(t)
        if hit is not None:
            return hit
        r = cf_lg(self.c, table, p, q)
        self.col[r[0]] = t if r[1] else t ^ self.mask
        self._put(t, r)
        return r

    def AND(self, p, q):
        return self.lg(0b1000, p, q)

    def OR(self, p, q):
        return self.lg(0b1110, p, q)

    def XOR(self, p, q):
        return self.lg(0b0110, p, q)


def cf_input_column(m, p):
    """Bit-sliced column of query bit p over all 2^m queries (bit x of the column is bit p of x)."""
    per = 1 << (p + 1)
    unit = ((1 << (1 << p)) - 1) << (1 << p)
    return unit * (((1 << (1 << m)) - 1) // ((1 << per) - 1))


def cf_heavy_count(m, D):
    """N_H = number of y in {0,1}^m with |y| >= D."""
    return sum(comb(m, s) for s in range(D, m + 1))


def cf_rank(m, D, y):
    """Direct definition: the address of y, #{heavy y' < y} (heavy: |y'| >= D, integers ordered as usual)."""
    return sum(1 for u in range(y) if bin(u).count("1") >= D)


def cf_add_const_gated(h, acc, sel, K, width):
    """acc + (sel ? K : 0) on `width` bits, ripple carry: sum = a XOR k XOR carry, carry' = ak OR carry(a XOR k)."""
    out, carry = [], CL0
    for b in range(width):
        kb = sel if (K >> b) & 1 else CL0
        a = acc[b] if b < len(acc) else CL0
        x = h.XOR(a, kb)
        out.append(h.XOR(x, carry))
        carry = h.OR(h.AND(a, kb), h.AND(carry, x))
    return out


def cf_address(h, y, m, D, width):
    """Address circuit for the read of y (literals y[0..m-1]): A(y) = #{heavy y' < y}
        = sum over j with y_j = 1 of N(j, D - c_j),  c_j = #{p > j : y_p = 1},  N(j, d) = #{u in {0,1}^j : |u| >= d},
    scanning j = m-1, ..., 0 with the thermometer T[k] = [c_j >= k] (k = 0..D, T[0] = 1)."""
    T = [CL1] + [CL0] * D
    acc = []
    for j in range(m - 1, -1, -1):
        for k in range(D):
            sel = h.AND(y[j], h.AND(T[k], cf_neg(T[k + 1])))
            K = sum(comb(j, s) for s in range(D - k, j + 1))
            if K and not cf_is_const(sel):
                acc = cf_add_const_gated(h, acc, sel, K, width)
        sel = h.AND(y[j], T[D])
        if not cf_is_const(sel):
            acc = cf_add_const_gated(h, acc, sel, 1 << j, width)
        T = [CL1] + [h.OR(T[k], h.AND(T[k - 1], y[j])) for k in range(1, D + 1)]
    return acc + [CL0] * (width - len(acc))


def cf_heavy(h, y, D):
    """[|y| >= D] by the same thermometer scan."""
    T = [CL1] + [CL0] * D
    for j in range(len(y) - 1, -1, -1):
        T = [CL1] + [h.OR(T[k], h.AND(T[k - 1], y[j])) for k in range(1, D + 1)]
    return T[D]


def cf_read_sets(m, D):
    """The sets E with |E| <= r in the answer order (by size, then lexicographically)."""
    r = (D - 1) // 2
    return [E for s in range(r + 1) for E in combinations(range(m), s)]


def _cf_cols(c, inputs, m):
    return {u: cf_input_column(m, p) for p, u in enumerate(inputs)}


def _cf_eval_all(c, cols, mask):
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[i] = _slice(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = ~val[nd[1]] & mask
    return val


def cf_reachable(c, outs):
    seen, stack = set(), [o for o in outs if o >= 0]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        nd = c.nodes[v]
        if nd[0] == "g":
            stack += [u for u in nd[2:] if u >= 0]
        elif nd[0] == "not" and nd[1] >= 0:
            stack.append(nd[1])
    return seen


def cf_greedy_pass(c, cols, out_lits, mask):
    """One pass of the exact greedy pruning of rules section 5 kind 3 over the executions given by `cols`
    (proof.md section I.4.2(d)).  Reachable gates are visited in increasing node number.  For gate g, the
    replacements 0, 1, a, NOT a, b, NOT b (a, b its current input literals) are tried in this order, and the first one
    that leaves every output column unchanged is applied at once.  If none is, g is replaced by the smallest wire
    u < g (an input wire, or a gate reachable at the start of the pass and not yet replaced) whose column equals g's column (u, positive) or its complement (u, negated), if there is one.
    Applying a replacement rewires g's consumers, and the output literals that referred to g, to the replacement
    literal and propagates the changed columns.  Every replacement literal is a constant or a wire numbered below
    g, so increasing node number stays a topological order of the current circuit (invariant (T) of proof.md).
    Returns (substitutions, number applied, current output literals)."""
    import heapq
    nodes = c.nodes
    outl = list(out_lits)
    outw = {p[0] for p in outl if not cf_is_const(p)}
    reach = cf_reachable(c, sorted(outw))
    ins = {v: [(nodes[v][2], 1), (nodes[v][3], 1)] for v in reach if nodes[v][0] == "g"}
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    def lv(p):
        x = val[p[0]]
        return x if p[1] else ~x & mask
    for v in sorted(ins):
        val[v] = _slice(nodes[v][1], lv(ins[v][0]), lv(ins[v][1]), mask)
    cons = {}
    for v, (p, q) in ins.items():
        cons.setdefault(p[0], set()).add(v)
        cons.setdefault(q[0], set()).add(v)
    byval = {}
    for v in sorted(set(reach) | set(cols)):
        byval.setdefault(val[v], []).append(v)
    alive = set(reach) | set(cols)
    subst = {}

    def first_redundant(g, deltas):
        """Index of the first acceptable replacement in the order given, or None.  deltas[k] is the set of
        lanes (executions) on which replacement k differs from g.  A replacement equal to g on every lane is
        acceptable.  Lanes are independent executions, and on a lane where replacement k differs from g it takes
        the value NOT g there; so replacement k changes an output exactly on the lanes of deltas[k] where forcing
        g to its complement changes an output.  That set (obs) is computed by one event-driven propagation of
        the complement of g in increasing node number, stopped as soon as every candidate before the first
        zero delta is refuted.  A changed value is dropped once all its consumers have been evaluated."""
        z0 = next((k for k, d in enumerate(deltas) if not d), None)   # first replacement equal to g everywhere
        pend = [k for k, d in enumerate(deltas) if d and (z0 is None or k < z0)]
        if not pend or g in outw:
            return z0
        obs = 0
        new = {g: ~val[g] & mask}
        left = {g: len(cons.get(g, ()))}           # consumers of a changed wire not yet evaluated
        heap = list(cons.get(g, ()))
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            p, q = ins[y]
            a = new.get(p[0], val[p[0]])
            b = new.get(q[0], val[q[0]])
            v = _slice(nodes[y][1], a if p[1] else ~a & mask, b if q[1] else ~b & mask, mask)
            for x in {p[0], q[0]}:                 # a changed value is dropped once all its consumers are done
                if x in left:
                    left[x] -= 1
                    if not left[x]:
                        del left[x], new[x]
            if v != val[y]:
                if y in outw:
                    obs |= v ^ val[y]
                    pend = [k for k in pend if not (deltas[k] & obs)]
                    if not pend:
                        return z0
                cy = cons.get(y, ())
                if cy:
                    new[y] = v
                    left[y] = len(cy)
                    for z in cy:
                        heapq.heappush(heap, z)
        return pend[0] if pend else z0

    def compose(s, lit):
        if cf_is_const(lit):
            return CL1 if cf_cval(lit) ^ (1 - s) else CL0
        return (lit[0], lit[1] if s else 1 - lit[1])

    def apply(g, lit):
        assert cf_is_const(lit) or lit[0] < g
        changed = []
        for y in list(cons.get(g, ())):
            pq = ins[y]
            for t in (0, 1):
                if pq[t][0] == g:
                    pq[t] = compose(pq[t][1], lit)
                    if not cf_is_const(pq[t]):
                        cons.setdefault(pq[t][0], set()).add(y)
            changed.append(y)
        if g in outw:
            for k, p in enumerate(outl):
                if p[0] == g:
                    outl[k] = compose(p[1], lit)
            outw.discard(g)
            if not cf_is_const(lit):
                outw.add(lit[0])
        cons[g] = set()
        alive.discard(g)
        subst[g] = lit
        for p in ins[g]:
            cons.get(p[0], set()).discard(g)
        heap = changed[:]
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            nv = _slice(nodes[y][1], lv(ins[y][0]), lv(ins[y][1]), mask)
            if nv != val[y]:
                byval[val[y]].remove(y)
                val[y] = nv
                byval.setdefault(nv, []).append(y)
                for z in cons.get(y, ()):
                    heapq.heappush(heap, z)

    applied = 0
    for g in sorted(ins):
        if g not in alive or (not cons.get(g) and g not in outw):
            continue
        p, q = ins[g]
        reps = ((0, CL0), (mask, CL1), (lv(p), p), (~lv(p) & mask, cf_neg(p)), (lv(q), q), (~lv(q) & mask, cf_neg(q)))
        k = first_redundant(g, [r ^ val[g] for r, _ in reps])
        if k is not None:
            apply(g, reps[k][1])
            applied += 1
        else:
            cands = sorted([(u, 1) for u in byval.get(val[g], []) if u < g and u in alive]
                           + [(u, 0) for u in byval.get(~val[g] & mask, []) if u < g and u in alive])
            if cands:
                apply(g, cands[0])
                applied += 1
    return subst, applied, outl


def cf_rebuild(c, inputs, out_lits, subst, track=False):
    """Copy the part of c feeding out_lits into a fresh Circuit, each gate in `subst` replaced by its literal
    (folding and merging re-applied).  With track=True the map old wire -> new literal is left in n.track."""
    n = Circuit()
    mp = {u: (n.input(), 1) for u in inputs}
    memo = {}

    def lit(p):
        if cf_is_const(p):
            return p
        r = node(p[0])
        return r if p[1] else cf_neg(r)

    def node(u):
        stack = [u]
        while stack:
            v = stack[-1]
            if v in memo:
                stack.pop()
                continue
            if v in subst:
                s = subst[v]
                if cf_is_const(s) or s[0] in memo:
                    memo[v] = lit(s)
                    stack.pop()
                else:
                    stack.append(s[0])
                continue
            if v in mp:
                memo[v] = mp[v]
                stack.pop()
                continue
            nd = c.nodes[v]
            if nd[0] == "not":
                if nd[1] >= 0 and nd[1] not in memo:
                    stack.append(nd[1])
                    continue
                memo[v] = cf_neg(memo[nd[1]] if nd[1] >= 0 else (nd[1], 1))
                stack.pop()
                continue
            need = [x for x in (nd[2], nd[3]) if x >= 0 and x not in memo]
            if need:
                stack += need
                continue
            a = memo.get(nd[2], CL0 if nd[2] == ZERO else CL1) if nd[2] < 0 else memo[nd[2]]
            b = memo.get(nd[3], CL0 if nd[3] == ZERO else CL1) if nd[3] < 0 else memo[nd[3]]
            memo[v] = cf_lg(n, nd[1], a, b)
            stack.pop()
        return memo[u]

    outs = [lit(p) for p in out_lits]
    if track:
        n.track = dict(mp)
        n.track.update(memo)
    return n, [mp[u][0] for u in inputs], outs


def cf_prune(c, inputs, out_lits, m, colsfn=None, mask=None):
    """Exact greedy pruning to a fixed point: greedy pass, rebuild, repeat until a pass applies nothing.  The
    executions are all 2^m assignments of the inputs, or those given by colsfn(inputs) (bit-sliced) with `mask`."""
    if colsfn is None:
        mask = (1 << (1 << m)) - 1
        colsfn = lambda ins: {u: cf_input_column(m, p) for p, u in enumerate(ins)}
    rounds = 0
    while True:
        subst, applied, cur = cf_greedy_pass(c, colsfn(inputs), out_lits, mask)
        rounds += 1
        if not applied:
            return c, inputs, out_lits, rounds
        c, inputs, out_lits = cf_rebuild(c, inputs, cur, subst)


def cf_find_removable(c, inputs, out_lits, m, cols=None, mask=None):
    """Independent final check (no substitution is applied): every reachable gate is tested against 0, 1, a,
    NOT a, b, NOT b (event-driven re-evaluation of its descendants), and its column is compared with every other
    reachable non-descendant wire and every input wire, and their negations.  Returns the list of gates for which some replacement leaves
    every output column unchanged on all 2^m queries."""
    import heapq
    if cols is None:
        mask = (1 << (1 << m)) - 1
        cols = _cf_cols(c, inputs, m)
    val = _cf_eval_all(c, cols, mask)
    outw = sorted({p[0] for p in out_lits if p[0] >= 0})
    reach = cf_reachable(c, outw)
    order = sorted(reach)
    cons = {}
    for v in order:
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in nd[2:]:
                cons.setdefault(u, []).append(v)
        elif nd[0] == "not":
            cons.setdefault(nd[1], []).append(v)
    outset = set(outw)
    colpos = {}
    for v in sorted(set(order) | set(inputs)):          # every reachable wire and every input wire
        colpos.setdefault(val[v], []).append(v)

    def unchanged(g, rep):
        if rep == val[g]:
            return True
        if g in outset:
            return False
        new = {g: rep}
        heap = list(cons.get(g, ()))
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            ny = c.nodes[y]
            if ny[0] == "g":
                v = _slice(ny[1], new.get(ny[2], val[ny[2]]), new.get(ny[3], val[ny[3]]), mask)
            else:
                v = ~new.get(ny[1], val[ny[1]]) & mask
            if v != val[y]:
                if y in outset:
                    return False
                new[y] = v
                for z in cons.get(y, ()):
                    heapq.heappush(heap, z)
        return True

    bad = []
    for g in order:
        nd = c.nodes[g]
        if nd[0] != "g":
            continue
        a, b = val[nd[2]], val[nd[3]]
        if any(unchanged(g, rep) for rep in (0, mask, a, ~a & mask, b, ~b & mask)):
            bad.append(g)
            continue
        others = [u for u in colpos.get(val[g], []) + colpos.get(~val[g] & mask, []) if u != g]
        if others:
            desc, st = set(), [g]
            while st:
                v = st.pop()
                for y in cons.get(v, ()):
                    if y not in desc:
                        desc.add(y)
                        st.append(y)
            if any(u not in desc for u in others):
                bad.append(g)
    return bad


_CF_ANSWER = {}
_CF_HEAVY = {}


def cf_width(m, D):
    return max(1, (cf_heavy_count(m, D) - 1).bit_length())


def cf_template(m, D, kind):
    """The pruned template of one read: kind "address" is A(y) = cf_address(y) (width bits), kind "heavy" is
    [|y| >= D] = cf_heavy(y), built over m fresh inputs y with functional hashing (CFHash) and pruned exactly
    (cf_prune over all 2^m inputs).  Returns (circuit, inputs, output literals, reachable nodes in order)."""
    t = CFHash(m)
    if kind == "address":
        tl = cf_address(t, list(t.q), m, D, cf_width(m, D))
    else:
        tl = [cf_heavy(t, list(t.q), D)]
    tc, tin, tl, _ = cf_prune(t.c, list(t.c.inputs), tl, m)
    order = sorted(cf_reachable(tc, [p[0] for p in tl if not cf_is_const(p)]))
    return tc, tin, tl, order


def _cf_instantiate_explicit(m, D, kind):
    """Reference instantiation with explicit columns (used by the small-case test only): the pruned template is
    instantiated for every E in read order on y = q XOR 1_E (each gate's inputs are the instantiated literals of
    the template gate's inputs, the negations of 1_E absorbed into literal polarities), with functional hashing
    (CFHash) over the shared m query wires."""
    tc, tin, tl, order = cf_template(m, D, kind)
    h = CFHash(m)
    lits = []
    for E in cf_read_sets(m, D):
        mp = {u: (cf_neg(h.q[p]) if p in E else h.q[p]) for p, u in enumerate(tin)}

        def L(p):
            if cf_is_const(p):
                return p
            r = mp[p[0]]
            return r if p[1] else cf_neg(r)
        for v in order:
            nd = tc.nodes[v]
            if nd[0] == "g":
                mp[v] = h.lg(nd[1], L((nd[2], 1)), L((nd[3], 1)))
            elif nd[0] == "not":
                mp[v] = cf_neg(L((nd[1], 1)))
        lits += [L(p) for p in tl]
    return h.c, list(h.c.inputs), lits


def _cf_answer_unpruned(m, D):
    c, inputs, lits = _cf_instantiate_explicit(m, D, "address")
    return c, inputs, lits, cf_width(m, D)


def _cf_heavy_unpruned(m, D):
    return _cf_instantiate_explicit(m, D, "heavy")


def _cf_query_unpruned(m, D):
    """The unranking block of build_query(m, D) in literal form (NOT nodes absorbed), before pruning."""
    c0, s0, z0, v0, _ = build_query(m, D)
    vl = [(c0.nodes[u][1], 0) if (u >= 0 and c0.nodes[u][0] == "not") else (u, 1) for u in v0]
    c1, s1, vl = cf_rebuild(c0, list(s0), vl, {})
    return c1, s1, vl


def cf_greedy_pass_reference(c, cols, out_lits, mask):
    """Reference implementation of one greedy pass, written directly from the specification of proof.md
    section I.4.2(d) with no incremental bookkeeping: every trial replacement is judged by re-evaluating the whole
    rewired circuit from scratch and comparing all output columns with those of the circuit at the start of the
    pass.  Used only by the small-case test, which checks that it makes exactly the decisions of cf_greedy_pass."""
    nodes = c.nodes
    outl = list(out_lits)
    reach = cf_reachable(c, sorted({p[0] for p in outl if not cf_is_const(p)}))
    ins = {v: [(nodes[v][2], 1), (nodes[v][3], 1)] for v in reach if nodes[v][0] == "g"}

    def evaluate(ins_):
        val = {ZERO: 0, ONE: mask}
        val.update(cols)
        for v in sorted(ins_):
            (p, s), (q, t) = ins_[v]
            a, b = val[p], val[q]
            val[v] = _slice(nodes[v][1], a if s else ~a & mask, b if t else ~b & mask, mask)
        return val

    def outcols(val, ol):
        return [(val[p[0]] if p[1] else ~val[p[0]] & mask) for p in ol]

    def compose(s, lit):
        if cf_is_const(lit):
            return CL1 if cf_cval(lit) ^ (1 - s) else CL0
        return (lit[0], lit[1] if s else 1 - lit[1])

    def substituted(ins_, ol, g, lit):
        ins2 = {v: [compose(x[1], lit) if x[0] == g else x for x in pq] for v, pq in ins_.items() if v != g}
        ol2 = [compose(x[1], lit) if x[0] == g else x for x in ol]
        return ins2, ol2

    ref = outcols(evaluate(ins), outl)
    subst = {}
    for g in sorted(ins):
        if g not in ins:
            continue
        used = any(g == x[0] for v in ins if v != g for x in ins[v]) or any(x[0] == g for x in outl)
        if not used:
            continue
        val = evaluate(ins)
        a, b = ins[g]
        done = False
        for lit in (CL0, CL1, a, cf_neg(a), b, cf_neg(b)):
            ins2, ol2 = substituted(ins, outl, g, lit)
            if outcols(evaluate(ins2), ol2) == ref:
                ins, outl, subst[g], done = ins2, ol2, lit, True
                break
        if not done:
            wires = list(ins) + list(cols)
            cands = sorted([(u, 1) for u in wires if u < g and val[u] == val[g]]
                           + [(u, 0) for u in wires if u < g and val[u] == ~val[g] & mask])
            if cands:
                ins, outl = substituted(ins, outl, g, cands[0])
                subst[g] = cands[0]
    return subst, len(subst), outl


def cf_prune_reference_check(c, inputs, out_lits, cols_of, mask):
    """Run cf_prune's loop with both cf_greedy_pass and cf_greedy_pass_reference at every pass and assert that they
    make identical substitutions and produce identical output literals; returns the number of passes."""
    rounds = 0
    while True:
        cols = cols_of(inputs)
        fast = cf_greedy_pass(c, cols, out_lits, mask)
        refr = cf_greedy_pass_reference(c, cols, out_lits, mask)
        assert fast == refr, ("greedy pass differs from its reference", rounds)
        rounds += 1
        if not fast[1]:
            return rounds
        c, inputs, out_lits = cf_rebuild(c, inputs, fast[2], fast[0])


# ----------------------------------------------------------------------------- implicit columns (large instances)
class CFTranslatedColumns:
    """Bit-sliced columns over all 2^m queries, stored implicitly.  Every wire of an address circuit instantiated from
    a template (see cf_build_answer_translated) computes, on query x, a template wire's function at x XOR e for a
    fixed mask e, possibly negated: its column is the template column with lanes permuted by x -> x XOR e
    (translation), then complemented if negated.  A wire whose function has been changed by an applied substitution
    gets an explicit column (`ovr`).  get(v) recomputes a column on demand (with a small bounded cache), so memory
    is O(template + overrides) instead of O(gates * 2^m) bits."""

    def __init__(self, m, tcols, cap=4096):
        self.m = m
        self.mask = (1 << (1 << m)) - 1
        self.low = [~cf_input_column(m, p) & self.mask for p in range(m)]   # lanes with bit p = 0
        self.tcols = tcols                  # template wire -> explicit column
        self.rep = {}                       # wire -> (template wire, e, polarity)
        self.ovr = {ZERO: 0, ONE: self.mask}
        self.cache = {}
        self.old = {}
        self.cap = cap

    def translate(self, col, e):
        p = 0
        while e:
            if e & 1:
                s, lo = 1 << p, self.low[p]
                col = ((col >> s) & lo) | ((col & lo) << s)
            e >>= 1
            p += 1
        return col

    def get(self, v):
        x = self.ovr.get(v)
        if x is not None:
            return x
        x = self.cache.get(v)
        if x is not None:
            return x
        x = self.old.get(v)
        if x is None:
            tw, e, pol = self.rep[v]
            x = self.translate(self.tcols[tw], e)
            if not pol:
                x ^= self.mask
        if len(self.cache) >= self.cap:         # two generations: the older one is dropped
            self.old = self.cache
            self.cache = {}
        self.cache[v] = x
        return x

    def set(self, v, x):
        self.cache.pop(v, None)
        self.old.pop(v, None)
        self.ovr[v] = x


def _cf_struct_probe(c, table, p, q):
    """The literal of an existing gate structurally identical to the requested gate (same canonical truth table and
    input wires, as Circuit.gate would key it), or None.  Every gate of an instantiated circuit is built only after a
    functional-hashing miss, so such a gate is the unique wire with the requested column, and functional hashing
    would return exactly this literal; the probe only saves recomputing the column."""
    if cf_is_const(p) or cf_is_const(q) or p[0] == q[0]:
        return None
    t = 0
    for x in (0, 1):
        for y in (0, 1):
            X = x if p[1] else 1 - x
            Y = y if q[1] else 1 - y
            if (table >> (2 * X + Y)) & 1:
                t |= 1 << (2 * x + y)
    a, b = p[0], q[0]
    if a > b:
        a, b = b, a
        t = sum(((t >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
    if t in (0, 15, 0b1100, 0b0011, 0b1010, 0b0101):
        return None
    u = c.memo.get(("g", t, a, b))
    return None if u is None else (u, 1)


def cf_instantiate_translated(m, D, kind):
    """The circuit of _cf_instantiate_explicit (identical construction and node numbering) without explicit
    columns: the column of a new gate of instance E built from template gate v is the template column of v
    translated by 1_E; functional hashing looks a column up through a hash of the canonical column min(t, NOT t)
    and confirms a hit by exact comparison of recomputed columns.  Returns (circuit, inputs, literals, columns)."""
    tc, tin, tl, order = cf_template(m, D, kind)
    mask = (1 << (1 << m)) - 1
    tval = _cf_eval_all(tc, _cf_cols(tc, tin, m), mask)
    tcols = {v: tval[v] for v in order}
    tcols.update({u: tval[u] for u in tin})
    del tval
    cols = CFTranslatedColumns(m, tcols)
    c = Circuit()
    q = []
    by = {}
    for p, u in enumerate(tin):
        w_ = c.input()
        q.append((w_, 1))
        cols.rep[w_] = (u, 0, 1)
        x = tcols[u]
        by.setdefault(hash(min(x, x ^ mask)), []).append(w_)
    lits = []
    for E in cf_read_sets(m, D):
        e = sum(1 << p for p in E)
        mp = {u: (cf_neg(q[p]) if p in E else q[p]) for p, u in enumerate(tin)}

        def L(p_):
            if cf_is_const(p_):
                return p_
            r = mp[p_[0]]
            return r if p_[1] else cf_neg(r)
        for v in order:
            nd = tc.nodes[v]
            if nd[0] == "not":
                mp[v] = cf_neg(L((nd[1], 1)))
                continue
            if nd[0] != "g":
                continue
            pa, pb = L((nd[2], 1)), L((nd[3], 1))
            r = _cf_struct_probe(c, nd[1], pa, pb)
            if r is not None:                   # an identical gate exists: it is the unique wire with this column
                mp[v] = r
                continue
            x = cols.translate(tcols[v], e)
            if x == 0:
                mp[v] = CL0
                continue
            if x == mask:
                mp[v] = CL1
                continue
            k = hash(min(x, x ^ mask))
            r = None
            for u in by.get(k, ()):
                y = cols.get(u)
                if y == x:
                    r = (u, 1)
                    break
                if y == x ^ mask:
                    r = (u, 0)
                    break
            if r is None:
                r = cf_lg(c, nd[1], pa, pb)
                assert not cf_is_const(r) and r[0] not in cols.rep
                cols.rep[r[0]] = (v, e, r[1])
                by.setdefault(k, []).append(r[0])
            mp[v] = r
        lits += [L(p_) for p_ in tl]
    c.memo = {}                             # no gate is added after this point
    return c, [u for u, _ in q], lits, cols


def cf_greedy_pass_translated(c, cols, out_lits):
    """cf_greedy_pass with columns read from a CFTranslatedColumns store: identical visiting order, identical
    replacement order, identical exact tests on all 2^m queries, identical substitutions."""
    import heapq
    mask = cols.mask
    nodes = c.nodes
    get = cols.get
    outl = list(out_lits)
    outw = {p[0] for p in outl if not cf_is_const(p)}
    reach = cf_reachable(c, sorted(outw))
    ins = {v: [(nodes[v][2], 1), (nodes[v][3], 1)] for v in reach if nodes[v][0] == "g"}
    inputs = [v for v in range(len(nodes)) if nodes[v][0] == "in"]

    def lv(p):
        x = get(p[0])
        return x if p[1] else x ^ mask

    cons = {}
    for v, (p, q) in ins.items():
        cons.setdefault(p[0], set()).add(v)
        cons.setdefault(q[0], set()).add(v)
    byval = {}
    for v in sorted(set(reach) | set(inputs)):
        byval.setdefault(hash(get(v)), []).append(v)
    alive = set(reach) | set(inputs)
    subst = {}

    def first_redundant(g, deltas):
        z0 = next((k for k, d in enumerate(deltas) if not d), None)   # first replacement equal to g everywhere
        pend = [k for k, d in enumerate(deltas) if d and (z0 is None or k < z0)]
        if not pend or g in outw:
            return z0
        obs = 0
        new = {g: get(g) ^ mask}
        left = {g: len(cons.get(g, ()))}           # consumers of a changed wire not yet evaluated
        heap = list(cons.get(g, ()))
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            p, q = ins[y]
            a = new[p[0]] if p[0] in new else get(p[0])
            b = new[q[0]] if q[0] in new else get(q[0])
            v = _slice(nodes[y][1], a if p[1] else a ^ mask, b if q[1] else b ^ mask, mask)
            for x in {p[0], q[0]}:                 # a changed value is dropped once all its consumers are done
                if x in left:
                    left[x] -= 1
                    if not left[x]:
                        del left[x], new[x]
            old = get(y)
            if v != old:
                if y in outw:
                    obs |= v ^ old
                    pend = [k for k in pend if not (deltas[k] & obs)]
                    if not pend:
                        return z0
                cy = cons.get(y, ())
                if cy:
                    new[y] = v
                    left[y] = len(cy)
                    for z in cy:
                        heapq.heappush(heap, z)
        return pend[0] if pend else z0

    def compose(s, lit):
        if cf_is_const(lit):
            return CL1 if cf_cval(lit) ^ (1 - s) else CL0
        return (lit[0], lit[1] if s else 1 - lit[1])

    def apply(g, lit):
        assert cf_is_const(lit) or lit[0] < g
        changed = []
        for y in list(cons.get(g, ())):
            pq = ins[y]
            for t in (0, 1):
                if pq[t][0] == g:
                    pq[t] = compose(pq[t][1], lit)
                    if not cf_is_const(pq[t]):
                        cons.setdefault(pq[t][0], set()).add(y)
            changed.append(y)
        if g in outw:
            for k, p in enumerate(outl):
                if p[0] == g:
                    outl[k] = compose(p[1], lit)
            outw.discard(g)
            if not cf_is_const(lit):
                outw.add(lit[0])
        cons[g] = set()
        alive.discard(g)
        subst[g] = lit
        for p in ins[g]:
            cons.get(p[0], set()).discard(g)
        heap = changed[:]
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            nv = _slice(nodes[y][1], lv(ins[y][0]), lv(ins[y][1]), mask)
            old = get(y)
            if nv != old:
                byval[hash(old)].remove(y)
                cols.set(y, nv)
                byval.setdefault(hash(nv), []).append(y)
                for z in cons.get(y, ()):
                    heapq.heappush(heap, z)

    applied = 0
    for g in sorted(ins):
        if g not in alive or (not cons.get(g) and g not in outw):
            continue
        p, q = ins[g]
        x = get(g)
        a, b = lv(p), lv(q)
        reps = ((0, CL0), (mask, CL1), (a, p), (a ^ mask, cf_neg(p)), (b, q), (b ^ mask, cf_neg(q)))
        k = first_redundant(g, [r ^ x for r, _ in reps])
        if k is not None:
            apply(g, reps[k][1])
            applied += 1
        else:
            cands = sorted([(u, 1) for u in byval.get(hash(x), []) if u < g and u in alive and get(u) == x]
                           + [(u, 0) for u in byval.get(hash(x ^ mask), []) if u < g and u in alive
                              and get(u) == x ^ mask])
            if cands:
                apply(g, cands[0])
                applied += 1
    return subst, applied, outl


def cf_rebuild_translated(c, inputs, out_lits, subst, cols):
    """cf_rebuild, carrying the column store over to the new numbering: a new wire inherits the implicit or
    explicit column of the old wire it copies (a copied gate computes the same function as the old wire, because
    the substitutions applied leave every wire's current column as stored)."""
    n, ins2, outs = cf_rebuild(c, inputs, out_lits, subst, track=True)
    new_cols = CFTranslatedColumns(cols.m, cols.tcols, cols.cap)
    for old, lit in n.track.items():
        if cf_is_const(lit) or lit[0] in new_cols.rep or lit[0] in new_cols.ovr:
            continue
        u = lit[0]
        if old in cols.ovr:
            x = cols.ovr[old]
            new_cols.ovr[u] = x if lit[1] else x ^ cols.mask
        else:
            tw, e, pol = cols.rep[old]
            new_cols.rep[u] = (tw, e, pol if lit[1] else 1 - pol)
    del n.track
    return n, ins2, outs, new_cols


def cf_prune_translated(c, inputs, out_lits, cols):
    rounds = 0
    while True:
        subst, applied, cur = cf_greedy_pass_translated(c, cols, out_lits)
        rounds += 1
        if not applied:
            return c, inputs, out_lits, rounds, cols
        c, inputs, out_lits, cols = cf_rebuild_translated(c, inputs, cur, subst, cols)


_CF_STATS = {}


def cf_template_size(m, D, kind):
    """Gates of the pruned template that feed its outputs."""
    tc, tin, tl, order = cf_template(m, D, kind)
    return sum(1 for v in order if tc.nodes[v][0] != "in")


def cf_stats(m, D, kind):
    """Construction statistics of the counted circuit: pruned template gates, gates after instantiation (before the
    final pruning), number of passes of the final pruning (the last applies nothing)."""
    if kind == "address":
        cf_build_answer(m, D)
    else:
        cf_build_heavy(m, D)
    return _CF_STATS[(m, D, kind)]


def cf_build_answer(m, D):
    """The address part of Answer_j (both servers identical): inputs q (m wires); for each E in read order the
    address literals of the read of y = q XOR 1_E, A(y) on width = bitlen(N_H - 1) bits.  The pruned template
    cf_template(m, D, "address") instantiated for every E with functional hashing (cf_instantiate_translated),
    then pruned exactly (cf_prune_translated, the greedy pass of cf_greedy_pass on all 2^m queries).  Cached."""
    key = (m, D)
    if key not in _CF_ANSWER:
        width = cf_width(m, D)
        c0, inputs0, lits0, cols = cf_instantiate_translated(m, D, "address")
        Es = cf_read_sets(m, D)
        inst = c0.size([p[0] for p in lits0 if not cf_is_const(p)])
        c, inputs, lits, rounds, _ = cf_prune_translated(c0, inputs0, lits0, cols)
        del c0, cols
        _CF_STATS[(m, D, "address")] = {"template_gates": cf_template_size(m, D, "address"),
                                         "instantiated_gates": inst, "passes": rounds}
        _CF_ANSWER[key] = (c, inputs, [lits[i * width:(i + 1) * width] for i in range(len(Es))], width)
    return _CF_ANSWER[key]


def cf_build_heavy(m, D):
    """The heaviness predicates of one server's reads, inside Reconstruct: inputs q_j (m wires), outputs
    h_E = [|q_j XOR 1_E| >= D] for every E in read order.  The pruned template cf_template(m, D, "heavy")
    instantiated for every E with functional hashing, then pruned exactly, as in cf_build_answer.  Cached."""
    key = (m, D)
    if key not in _CF_HEAVY:
        c0, inputs0, lits0, cols = cf_instantiate_translated(m, D, "heavy")
        inst = c0.size([p[0] for p in lits0 if not cf_is_const(p)])
        c, inputs, lits, rounds, _ = cf_prune_translated(c0, inputs0, lits0, cols)
        del c0, cols
        _CF_STATS[(m, D, "heavy")] = {"template_gates": cf_template_size(m, D, "heavy"),
                                       "instantiated_gates": inst, "passes": rounds}
        _CF_HEAVY[key] = (c, inputs, lits)
    return _CF_HEAVY[key]


_CF_QUERY = {}


def _cf_rank_columns(m, D, inputs):
    """Bit-sliced columns of the rank wires over the valid ranks s in [0, C(m, D)) (bit t of a column = bit of s = t)."""
    T = comb(m, D)
    return {u: sum(1 << t for t in range(T) if (t >> j) & 1) for j, u in enumerate(inputs)}


def cf_build_query(m, D):
    """The counted query circuit of Part I: the starter's build_query(m, D), then its unranking block (the gates
    feeding v) pruned exactly by cf_prune over every valid rank s < C(m, D), then q2_p = z_p XOR v_p (polarity
    absorbed, i.e. XNOR for a negated v_p).  Returns (circuit, s wires, z wires, v literals, q2 literals).  Cached."""
    key = (m, D)
    if key not in _CF_QUERY:
        T = comb(m, D)
        c1, s1, vl = _cf_query_unpruned(m, D)                 # literal form: NOT nodes absorbed into literals
        cu, su, vl, _ = cf_prune(c1, s1, vl, m, lambda ins: _cf_rank_columns(m, D, ins), (1 << T) - 1)
        # rebuild with the coin inputs and the q2 XORs
        c = Circuit()
        s = [c.input() for _ in su]
        z = [c.input() for _ in range(m)]
        mp = dict(zip(su, [(u, 1) for u in s]))
        memo = {}

        def node(u):
            if u in memo:
                return memo[u]
            if u in mp:
                r = mp[u]
            else:
                nd = cu.nodes[u]
                a = (nd[2], 1) if nd[2] < 0 else node(nd[2])
                b = (nd[3], 1) if nd[3] < 0 else node(nd[3])
                r = cf_lg(c, nd[1], a, b)
            memo[u] = r
            return r

        v = []
        for p in vl:
            if cf_is_const(p):
                v.append(p)
            else:
                r = node(p[0])
                v.append(r if p[1] else cf_neg(r))
        q2 = [cf_lg(c, 0b0110, (zw, 1), vp) for zw, vp in zip(z, v)]
        _CF_QUERY[key] = (c, s, z, v, q2)
    return _CF_QUERY[key]


def cf_Q(m, D):
    """G_Q: gates of cf_build_query feeding an output, plus one NOT gate per distinct negated v literal (the client
    state v is a circuit output, so a negated v_p needs an explicit NOT)."""
    c, s, z, v, q2 = cf_build_query(m, D)
    outs = [p[0] for p in v + q2 if not cf_is_const(p)]
    return c.size(outs) + len({p[0] for p in v if not cf_is_const(p) and p[1] == 0})


def cf_not_gates(lits):
    """NOT gates at read addresses: one per distinct negated non-constant address literal."""
    return len({p[0] for p in lits if not cf_is_const(p) and p[1] == 0})


def cf_GA(m, D):
    c, inputs, addrs, width = cf_build_answer(m, D)
    flat = [p for ad in addrs for p in ad]
    return c.size([p[0] for p in flat if not cf_is_const(p)]) + cf_not_gates(flat)


def cf_H(m, D):
    c, inputs, lits = cf_build_heavy(m, D)
    return c.size([p[0] for p in lits if not cf_is_const(p)])


def cf_GR(m, D, w=W):
    """Reconstruct: predicates pi_E (sum_{s=2..r} C(m, s) ANDs), two heaviness circuits (one per server, cf_H
    each), masks mu_{j,E} = pi_E AND h_{j,E} for |E| >= 1 (2 (V - 1) ANDs; mu_{j,emptyset} = h_{j,emptyset}),
    w (2N - 1) gates for masking all N = 2V blocks and XOR-ing them, and the 3 (w - 1)-gate output selector."""
    r = (D - 1) // 2
    v = V(m, r)
    N = 2 * v
    return (sum(comb(m, s) for s in range(2, r + 1)) + 2 * cf_H(m, D) + 2 * (v - 1)
            + w * (2 * N - 1) + 3 * (w - 1))


def cf_point(m, D, w=W):
    if D % 2 == 0 or D < 3 or 2 * D > m:
        raise ValueError("needs odd D with 3 <= D <= m/2")
    r = (D - 1) // 2
    v = V(m, r)
    server = dict(S=w * cf_heavy_count(m, D), R=v, B=v, U=w * v, GA=cf_GA(m, D), GP=w * Z(m, D), Cq=m, Ca=w * v)
    return dict(family="compacted-finite-differences", variant="cfd-heavy-rank-4KiB", params=dict(m=m, D=D, k=w),
                n0=w * comb(m, D), servers=[dict(server), dict(server)], GQ=cf_Q(m, D), GR=cf_GR(m, D, w),
                kc="perfect", kp="perfect")


CF_PARAMS = [(10, 5), (11, 5), (12, 5), (13, 5), (15, 7)]
CF_LARGE_CASES = [(13, 5), (15, 7)]       # listed instances tested by cf_large_case_test (chunked)
CF_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 5), (12, 5)]
# cases at which cf_greedy_pass is compared, pass by pass, with cf_greedy_pass_reference (address and heaviness
# pruning); the query-circuit pruning is compared at every case of CF_CASES
CF_REFERENCE_CASES = [(6, 3), (7, 3), (8, 3)]
CF_PROTOCOL_CASES = [(6, 3, None), (7, 3, None), (8, 3, None), (10, 5, 24), (11, 5, 16), (12, 5, 8)]


def _cf_lit_col(val, p, mask):
    if cf_is_const(p):
        return mask if cf_cval(p) else 0
    return val[p[0]] if p[1] else ~val[p[0]] & mask


def _cf_tables(m, D):
    """Evaluate the built address and heaviness circuits on all 2^m queries: addr[e][x], heavy[e][x]."""
    mask = (1 << (1 << m)) - 1
    c, inputs, addrs, width = cf_build_answer(m, D)
    val = _cf_eval_all(c, _cf_cols(c, inputs, m), mask)
    A = []
    for ad in addrs:
        cols = [_cf_lit_col(val, p, mask) for p in ad]
        A.append([sum(((cols[b] >> x) & 1) << b for b in range(width)) for x in range(1 << m)])
    hc, hin, hl = cf_build_heavy(m, D)
    hv = _cf_eval_all(hc, _cf_cols(hc, hin, m), mask)
    H = []
    for p in hl:
        col = _cf_lit_col(hv, p, mask)
        H.append([(col >> x) & 1 for x in range(1 << m)])
    return A, H


def cf_query_exhaustive(m, D):
    """The counted query circuit (cf_build_query) on every valid rank s < C(m, D) and every coin string z in
    {0,1}^m (bit-sliced, rank-major): v = 1_S for the s-th D-subset in colex order (direct enumeration) and
    q2 = z XOR v; then the independent exact scan over every valid rank with the coin strings 0 and 1^m finds no
    removable gate and no gate equal to another non-descendant wire or its negation (a refutation on a subset of the
    valid executions is a refutation on all of them).  Returns the number of functional executions."""
    c, s, z, v, q2 = cf_build_query(m, D)
    sets = colex_subsets(m, D)
    T, M = len(sets), 1 << m
    E = T * M
    mask = (1 << E) - 1
    block = (1 << M) - 1
    cols = {}
    for j, u in enumerate(s):
        cols[u] = sum(block << (t * M) for t in range(T) if (t >> j) & 1)
    rep = mask // block
    for p_, u in enumerate(z):
        cols[u] = cf_input_column(m, p_) * rep
    val = _cf_eval_all(c, cols, mask)
    for p_ in range(m):
        want = sum(block << (t * M) for t, S in enumerate(sets) if p_ in S)
        assert _cf_lit_col(val, v[p_], mask) == want, ("query state", m, D, p_)
        assert _cf_lit_col(val, q2[p_], mask) == cols[z[p_]] ^ want, ("query q2", m, D, p_)
    # irredundancy: every valid rank, coins 0 and 1^m (a refutation on these executions is one on all of them)
    E2 = 2 * T
    mask2 = (1 << E2) - 1
    cols2 = {}
    for j, u in enumerate(s):
        cols2[u] = sum(3 << (2 * t) for t in range(T) if (t >> j) & 1)
    odd = sum(2 << (2 * t) for t in range(T))
    for u in z:
        cols2[u] = odd
    assert not cf_find_removable(c, s + z, v + q2, m, cols=cols2, mask=mask2), ("query removable gate", m, D)
    return E


def cf_heavy_output_certificate(m, D):
    """Output-level kind-3 check of the heaviness circuit inside the whole client: for every gate g and every
    replacement 0, 1, a, NOT a, b, NOT b, find a query value y and an index set S (|S| = D) such that the blocks whose
    mask flips, {E : h_E changes at y, E subset of S}, read at alpha(y XOR 1_E), have a non-zero XOR as linear forms
    of the database (support sets {T subset of y*, |T| = D} of the heavy point y* stored at that address).  Then the
    output bit changes for a suitable database (any copy c), for server 1 (q_1 = y) and server 2 (q_2 = y) alike.
    Returns the number of (gate, replacement) pairs refuted."""
    import heapq
    hc, hin, hl = cf_build_heavy(m, D)
    Es = cf_read_sets(m, D)
    mask = (1 << (1 << m)) - 1
    val = _cf_eval_all(hc, _cf_cols(hc, hin, m), mask)
    sets = colex_subsets(m, D)
    heavy = [y for y in range(1 << m) if bin(y).count("1") >= D]
    from itertools import combinations
    tindex = {sum(1 << q for q in T): t for t, T in enumerate(sets)}
    form = []
    for y in heavy:                         # bit t of form = [T_t subset of y], by enumerating the D-subsets of y
        bits = [q for q in range(m) if (y >> q) & 1]
        form.append(sum(1 << tindex[sum(1 << q for q in T)] for T in combinations(bits, D)))
    alpha, cnt = [0] * (1 << m), 0
    for y in range(1 << m):
        alpha[y] = cnt
        if bin(y).count("1") >= D:
            cnt += 1
    emask = [sum(1 << q for q in E) for E in Es]
    smask = [sum(1 << q for q in S) for S in sets]
    sup = [[sm for sm in smask if em & sm == em] for em in emask]
    outs = {}
    for k, p_ in enumerate(hl):
        outs.setdefault(p_[0], []).append(k)
    reach = sorted(cf_reachable(hc, list(outs)))
    assert all(hc.nodes[u][0] in ("g", "in") for u in reach), "reachable NOT node"
    cons = {}
    for u in reach:
        nd = hc.nodes[u]
        if nd[0] == "g":
            cons.setdefault(nd[2], []).append(u)
            cons.setdefault(nd[3], []).append(u)
    refuted = 0
    for g in reach:
        nd = hc.nodes[g]
        if nd[0] != "g":
            continue
        a, b = val[nd[2]], val[nd[3]]
        for rep in (0, mask, a, ~a & mask, b, ~b & mask):
            new = {g: rep}
            heap = list(cons.get(g, ()))
            heapq.heapify(heap)
            seen = set()
            while heap:
                u = heapq.heappop(heap)
                if u in seen:
                    continue
                seen.add(u)
                nu = hc.nodes[u]
                x = _slice(nu[1], new.get(nu[2], val[nu[2]]), new.get(nu[3], val[nu[3]]), mask)
                if x != val[u]:
                    new[u] = x
                    for z in cons.get(u, ()):
                        heapq.heappush(heap, z)
            diff = {}
            for u in new:                       # only changed wires can change an output
                for k in outs.get(u, ()):
                    diff[k] = new[u] ^ val[u]
            anyd = 0
            for d_ in diff.values():
                anyd |= d_
            assert anyd, ("heaviness gate replacement changes no output", m, D, g)
            ok = False
            yy = anyd
            nzk = sorted(k for k, d_ in diff.items() if d_)
            while yy and not ok:
                y = (yy & -yy).bit_length() - 1
                yy &= yy - 1
                F = [k for k in nzk if (diff[k] >> y) & 1]
                for k0 in F:                    # only an S containing some E_k (k in F) can give a non-zero XOR
                    for sm in sup[k0]:
                        acc = 0
                        for k in F:
                            if emask[k] & sm == emask[k]:
                                acc ^= form[alpha[y ^ emask[k]]]
                        if acc:
                            ok = True
                            break
                    if ok:
                        break
            assert ok, ("heaviness replacement invisible at the output", m, D, g)
            refuted += 1
    return refuted


def cf_small_case_test():
    """For every (m, D) in CF_CASES (including the three listed instances), on all 2^m queries:
      (1) the built address circuit gives A(q XOR 1_E) = #{heavy y' < q XOR 1_E} for every read E (direct
          definition cf_rank), always inside [0, N_H);
      (2) the built heaviness circuit gives [|q XOR 1_E| >= D] for every E;
      (3) the independent exact scan cf_find_removable finds no removable gate in either circuit (replacement by
          0, 1, a, NOT a, b, NOT b, or equality with another non-descendant wire or its negation);
      (4) no wire of the heaviness circuit computes the parity of all m query bits or its negation;
      (5) the counts cf_GA and cf_H equal the built circuits' reachable gate counts.
    Before that, the incremental greedy pass is compared, pass by pass, with the from-scratch reference
    cf_greedy_pass_reference (identical substitutions and output literals) on the address and heaviness circuits at
    CF_REFERENCE_CASES and on the query circuit's unranking block at every case of CF_CASES.
    Then the whole protocol is simulated (CF_PROTOCOL_CASES) with 16 copies of random databases: storage at the
    rank addresses, reads through the built address circuits, masking through the built heaviness circuits and
    pi_E, output bit c; every rank s, and every mask z (or the first `limit` masks of a fixed pseudo-random
    sequence); the output must equal x_i on every execution."""
    import random
    rep = {"cases": [], "protocol": [], "reference_pruning": []}
    for m, D in CF_REFERENCE_CASES:
        full = (1 << (1 << m)) - 1
        colsf = lambda ins, m=m: {u: cf_input_column(m, p_) for p_, u in enumerate(ins)}
        c0, i0, l0, _ = _cf_answer_unpruned(m, D)
        ra = cf_prune_reference_check(c0, i0, l0, colsf, full)
        c1, i1, l1 = _cf_heavy_unpruned(m, D)
        rh = cf_prune_reference_check(c1, i1, l1, colsf, full)
        rep["reference_pruning"].append({"params": [m, D], "circuit": "address+heaviness", "passes": [ra, rh]})
    rep["translated"] = []
    for m, D in CF_CASES:
        # the implicit-column pipeline used by cf_build_answer / cf_build_heavy builds exactly the circuits of the
        # explicit-column reference (instantiation and every pruning pass), and the chunked scan agrees with
        # cf_find_removable on the unpruned instantiated circuits (which do contain removable gates)
        row = {"params": [m, D]}
        for kind in ("address", "heavy"):
            c1, i1, l1 = _cf_instantiate_explicit(m, D, kind)
            c2_, i2, l2, cols = cf_instantiate_translated(m, D, kind)
            assert c1.nodes == c2_.nodes and i1 == i2 and l1 == l2, ("translated instantiation", m, D, kind)
            bad = cf_find_removable(c1, i1, l1, m)
            ng, unref, same = cf_chunked_scan(c1, i1, l1, m, cb=max(1, m - 2))
            assert set(unref) <= set(bad) and (not bad) == (not unref and not same), ("chunked scan", m, D, kind)
            p1 = cf_prune(c1, i1, l1, m)
            p2 = cf_prune_translated(c2_, i2, l2, cols)
            assert p1[0].nodes == p2[0].nodes and p1[1] == p2[1] and p1[2] == p2[2] and p1[3] == p2[3], \
                ("translated pruning", m, D, kind)
            row[kind] = {"unpruned_removable": len(bad), "chunked_unrefuted": len(unref), "passes": p1[3]}
        rep["translated"].append(row)
    for m, D in CF_CASES:
        c2, s2, v2 = _cf_query_unpruned(m, D)
        rq = cf_prune_reference_check(c2, s2, v2, lambda ins, m=m, D=D: _cf_rank_columns(m, D, ins),
                                      (1 << comb(m, D)) - 1)
        rep["reference_pruning"].append({"params": [m, D], "circuit": "query", "passes": rq})
    for m, D in CF_CASES:
        NH = cf_heavy_count(m, D)
        heavy = [y for y in range(1 << m) if bin(y).count("1") >= D]
        rank = {}
        cnt = 0
        for y in range(1 << m):
            rank[y] = cnt
            if bin(y).count("1") >= D:
                cnt += 1
        Es = cf_read_sets(m, D)
        A, H = _cf_tables(m, D)
        for E, Ae, He in zip(Es, A, H):
            e = sum(1 << p for p in E)
            for x in range(1 << m):
                y = x ^ e
                assert Ae[x] == rank[y] < NH, ("address", m, D, E, x)
                assert He[x] == (1 if bin(y).count("1") >= D else 0), ("heavy", m, D, E, x)
        c, inputs, addrs, width = cf_build_answer(m, D)
        flat = [p for ad in addrs for p in ad]
        assert not cf_find_removable(c, inputs, flat, m), ("address circuit removable gate", m, D)
        hc, hin, hl = cf_build_heavy(m, D)
        assert not cf_find_removable(hc, hin, hl, m), ("heaviness circuit removable gate", m, D)
        mask = (1 << (1 << m)) - 1
        par = 0
        for x in range(1 << m):
            if bin(x).count("1") & 1:
                par |= 1 << x
        hv = _cf_eval_all(hc, _cf_cols(hc, hin, m), mask)
        assert all(hv[u] not in (par, par ^ mask) for u in cf_reachable(hc, [p[0] for p in hl if p[0] >= 0])), \
            ("parity wire", m, D)
        assert cf_GA(m, D) == c.size([p[0] for p in flat if not cf_is_const(p)]) + cf_not_gates(flat)
        assert rank[(1 << m) - 1] == NH - 1 and len(heavy) == NH
        qex = cf_query_exhaustive(m, D)
        hcert = cf_heavy_output_certificate(m, D)
        assert all(p[1] == 1 and not cf_is_const(p) for p in flat + list(hl)), ("negated output literal", m, D)
        rep["cases"].append({"params": [m, D], "reads": len(Es), "N_H": NH, "GA": cf_GA(m, D), "H": cf_H(m, D),
                             "GQ": cf_Q(m, D), "starter_build_query_gates": Q(m, D), "queries": 1 << m,
                             "removable": 0, "query_executions": qex, "heaviness_output_refutations": hcert,
                             "address_construction": cf_stats(m, D, "address"),
                             "heaviness_construction": cf_stats(m, D, "heavy"), "positive_literals": True})
    for m, D, limit in CF_PROTOCOL_CASES:
        rng = random.Random(1000 * m + D)
        A, H = _cf_tables(m, D)
        Es = cf_read_sets(m, D)
        sets = colex_subsets(m, D)
        wsim = 16
        NH = cf_heavy_count(m, D)
        x = {T: rng.getrandbits(wsim) for T in sets}       # coefficient of T in all 16 copies (bit c = copy c)
        heavyset = [y for y in range(1 << m) if bin(y).count("1") >= D]
        DS = [0] * NH
        for addr_, y in enumerate(heavyset):
            acc = 0
            for T in sets:
                if all((y >> p) & 1 for p in T):
                    acc ^= x[T]
            DS[addr_] = acc
        zs = list(range(1 << m)) if limit is None else [rng.getrandbits(m) for _ in range(limit)]
        execs = junk = 0
        for s, S in enumerate(sets):
            v = sum(1 << p for p in S)
            for z in zs:
                acc = 0
                for j, q in ((0, z), (1, z ^ v)):
                    for ei, E in enumerate(Es):
                        blk = DS[A[ei][q]]
                        pi = all(p in S for p in E)
                        if pi and H[ei][q]:
                            acc ^= blk
                        elif pi and blk:
                            junk += 1
                assert acc == x[S], ("protocol", m, D, s, z)
                execs += 1
        rep["protocol"].append({"params": [m, D], "ranks": len(sets), "masks_per_rank": len(zs),
                                "executions": execs, "copies": wsim, "masked_nonzero_junk_blocks": junk})
    return rep

# ----------------------------------------------------------------------------- large listed instances: chunked tests
CF_CHUNK_BITS = 12          # executions are processed in chunks of 2^12 consecutive queries


def _cf_chunk_cols(inputs, m, j, cb):
    """Columns of the m query wires over the 2^cb queries x = j 2^cb + i (lane i = bit i)."""
    cm = (1 << (1 << cb)) - 1
    base = j << cb
    return {u: (cf_input_column(cb, p) if p < cb else (cm if (base >> p) & 1 else 0)) for p, u in enumerate(inputs)}


def cf_chunked_outputs(c, inputs, lits, m, cb=CF_CHUNK_BITS):
    """Evaluate c on every one of the 2^m queries, 2^cb queries at a time (_cf_eval_all on each chunk); returns the
    full 2^m-bit column of every output literal, assembled from the chunks."""
    cm = (1 << (1 << cb)) - 1
    full = [0] * len(lits)
    for j in range(1 << (m - cb)):
        val = _cf_eval_all(c, _cf_chunk_cols(inputs, m, j, cb), cm)
        for k, p in enumerate(lits):
            full[k] |= _cf_lit_col(val, p, cm) << (j << cb)
        del val
    return full


def cf_chunked_scan(c, inputs, lits, m, cb=CF_CHUNK_BITS):
    """Independent exact kind-3 scan over all 2^m queries, in chunks: for every reachable gate g and every
    replacement 0, 1, a, NOT a, b, NOT b (a, b its input literals), the pair is refuted as soon as, on some chunk,
    the replacement changes some output literal on some query of the chunk (event-driven propagation of the
    complement of g; lanes are independent executions).  A pair refuted on a chunk is refuted.  Equal wires: every
    reachable wire and every input wire gets the hash chain of its chunk columns, normalised so that its value on
    query 0 is 0 (complemented otherwise); two wires are equal or complementary iff their normalised columns agree on
    every chunk, so pairwise distinct chains (BLAKE2b digests chained over the chunks) prove that no wire equals another wire or its negation.  Returns
    (number of gates, gates with an unrefuted replacement, groups of wires with equal chains)."""
    import heapq
    cm = (1 << (1 << cb)) - 1
    outw = {p[0] for p in lits if not cf_is_const(p)}
    reach = sorted(cf_reachable(c, sorted(outw)))
    assert all(c.nodes[u][0] in ("g", "in") for u in reach), "reachable NOT node"
    gates = [g for g in reach if c.nodes[g][0] == "g"]
    cons = {}
    for g in gates:
        nd = c.nodes[g]
        cons.setdefault(nd[2], []).append(g)
        cons.setdefault(nd[3], []).append(g)
    pending = {g: [0, 1, 2, 3, 4, 5] for g in gates}
    wires = sorted(set(reach) | set(inputs))
    import hashlib
    nb = (1 << cb) // 8
    chain = {u: b"" for u in wires}
    flip = {}
    for j in range(1 << (m - cb)):
        val = _cf_eval_all(c, _cf_chunk_cols(inputs, m, j, cb), cm)
        if j == 0:
            flip = {u: val[u] & 1 for u in wires}
        for u in wires:
            chain[u] = hashlib.blake2b(chain[u] + (val[u] ^ cm if flip[u] else val[u]).to_bytes(nb, "little"),
                                       digest_size=16).digest()
        for g in list(pending):
            nd = c.nodes[g]
            x, a, b = val[g], val[nd[2]], val[nd[3]]
            reps = (0, cm, a, a ^ cm, b, b ^ cm)
            pend = [k for k in pending[g] if (reps[k] ^ x)]
            # a replacement equal to g on this chunk is left pending (it may differ on other chunks)
            keep = [k for k in pending[g] if not (reps[k] ^ x)]
            if g in outw:
                pend = []
            else:
                obs = 0
                new = {g: x ^ cm}
                heap = list(cons.get(g, ()))
                heapq.heapify(heap)
                seen = set()
                while heap and pend:
                    y = heapq.heappop(heap)
                    if y in seen:
                        continue
                    seen.add(y)
                    ny = c.nodes[y]
                    v = _slice(ny[1], new.get(ny[2], val[ny[2]]), new.get(ny[3], val[ny[3]]), cm)
                    if v != val[y]:
                        if y in outw:
                            obs |= v ^ val[y]
                            pend = [k for k in pend if not ((reps[k] ^ x) & obs)]
                        new[y] = v
                        for z in cons.get(y, ()):
                            heapq.heappush(heap, z)
                del new
            rest = keep + pend
            if rest:
                pending[g] = sorted(rest)
            else:
                del pending[g]
        del val
    groups = {}
    for u in wires:
        groups.setdefault(chain[u], []).append(u)
    same = [g_ for g_ in groups.values() if len(g_) > 1]
    return len(gates), sorted(pending), same


def _cf_rank_bit_columns(m, D):
    """Direct computation: column of bit b of rank(y) = #{heavy y' < y} and column of [|y| >= D], over all y."""
    width = cf_width(m, D)
    cols = [0] * width
    hcol = 0
    cnt = 0
    for y in range(1 << m):
        for b in range(width):
            if (cnt >> b) & 1:
                cols[b] |= 1 << y
        if bin(y).count("1") >= D:
            hcol |= 1 << y
            cnt += 1
    return cols, hcol, cnt


def cf_large_case_test(m, D, ranks=48, masks=2):
    """Exhaustive tests of the counted circuits at one (large) instance, using chunked evaluation so that memory
    stays small:
      (1) address circuit: for every read E and every query x in {0,1}^m, A(x XOR 1_E) = rank(x XOR 1_E) (direct
          count), compared as full columns (the expected column of E is the direct rank column translated by 1_E);
      (2) heaviness circuit: [|x XOR 1_E| >= D] for every E and x, likewise;
      (3) the independent chunked kind-3 scan (cf_chunked_scan) on both circuits: no removable gate, no two equal
          or complementary wires;
      (4) no heaviness wire computes the parity of the m query bits or its negation;
      (5) the counts cf_GA and cf_H equal the built circuits' reachable gate counts;
      (6) the query circuit on every valid rank and every coin string (cf_query_exhaustive_chunked);
      (7) cf_heavy_output_certificate (output-level kind 3 of the heaviness circuit);
      (8) the whole protocol on `ranks` ranks spread over [0, C(m, D)) (always including 0 and C(m, D) - 1) times
          `masks` pseudo-random masks, 16 random databases, output bit = x_i on every execution."""
    import random
    rep = {"params": [m, D]}
    width = cf_width(m, D)
    Es = cf_read_sets(m, D)
    rcols, hcol, NH = _cf_rank_bit_columns(m, D)
    assert NH == cf_heavy_count(m, D)
    tr = CFTranslatedColumns(m, {})
    c, inputs, addrs, w_ = cf_build_answer(m, D)
    flat = [p for ad in addrs for p in ad]
    full = cf_chunked_outputs(c, inputs, flat, m)
    for i, E in enumerate(Es):
        e = sum(1 << p for p in E)
        for b in range(width):
            assert full[i * width + b] == tr.translate(rcols[b], e), ("address", m, D, E, b)
    del full
    ng, unref, same = cf_chunked_scan(c, inputs, flat, m)
    assert not unref and not same, ("address circuit removable gate / equal wires", m, D, len(unref), len(same))
    assert cf_GA(m, D) == c.size([p[0] for p in flat if not cf_is_const(p)]) + cf_not_gates(flat)
    assert all(p[1] == 1 and not cf_is_const(p) for p in flat), ("address literal negated or constant", m, D)
    rep["address"] = {"reads": len(Es), "queries": 1 << m, "gates": ng, "GA": cf_GA(m, D), "removable": 0,
                      "positive_literals": True}
    rep["address"].update(cf_stats(m, D, "address"))
    hc, hin, hl = cf_build_heavy(m, D)
    hfull = cf_chunked_outputs(hc, hin, hl, m)
    for i, E in enumerate(Es):
        assert hfull[i] == tr.translate(hcol, sum(1 << p for p in E)), ("heavy", m, D, E)
    del hfull
    ngh, unrefh, sameh = cf_chunked_scan(hc, hin, hl, m)
    assert not unrefh and not sameh, ("heaviness circuit removable gate / equal wires", m, D)
    mask = (1 << (1 << m)) - 1
    par = 0
    for x in range(1 << m):
        if bin(x).count("1") & 1:
            par |= 1 << x
    hv = _cf_eval_all(hc, _cf_cols(hc, hin, m), mask)
    assert all(hv[u] not in (par, par ^ mask) for u in cf_reachable(hc, [p[0] for p in hl if p[0] >= 0])), \
        ("parity wire", m, D)
    del hv
    assert all(p[1] == 1 and not cf_is_const(p) for p in hl), ("heaviness literal negated or constant", m, D)
    rep["heaviness"] = {"gates": ngh, "H": cf_H(m, D), "removable": 0, "positive_literals": True}
    rep["heaviness"].update(cf_stats(m, D, "heavy"))
    rep["starter_build_query_gates"] = Q(m, D)
    rep["GQ"] = cf_Q(m, D)
    rep["query_executions"] = cf_query_exhaustive_chunked(m, D)
    rep["heaviness_output_refutations"] = cf_heavy_output_certificate(m, D)
    # (8) protocol on a spread of ranks
    rng = random.Random(1000 * m + D)
    sets = colex_subsets(m, D)
    T = len(sets)
    rk = sorted({0, T - 1} | {(i * (T - 1)) // (ranks - 1) for i in range(ranks)})
    queries = set()
    plan = []
    for s in rk:
        v = sum(1 << p for p in sets[s])
        zs = [rng.getrandbits(m) for _ in range(masks)]
        plan.append((s, v, zs))
        for z in zs:
            queries.add(z)
            queries.add(z ^ v)
    queries = sorted(queries)
    # addresses and heaviness of every read at those queries, from the built circuits (one chunk of queries)
    qcols = {u: sum(((x >> p) & 1) << i for i, x in enumerate(queries)) for p, u in enumerate(inputs)}
    qm = (1 << len(queries)) - 1
    val = _cf_eval_all(c, qcols, qm)
    A = {}
    for i in range(len(Es)):
        cols_ = [_cf_lit_col(val, p, qm) for p in addrs[i]]
        for li, x in enumerate(queries):
            A[(i, x)] = sum(((cols_[b] >> li) & 1) << b for b in range(width))
    del val
    hq = {u: sum(((x >> p) & 1) << i for i, x in enumerate(queries)) for p, u in enumerate(hin)}
    hval = _cf_eval_all(hc, hq, qm)
    H = {}
    for i, p in enumerate(hl):
        col = _cf_lit_col(hval, p, qm)
        for li, x in enumerate(queries):
            H[(i, x)] = (col >> li) & 1
    del hval
    wsim = 16
    xdb = {T_: rng.getrandbits(wsim) for T_ in sets}
    from itertools import combinations
    heavy_y = [y for y in range(1 << m) if bin(y).count("1") >= D]
    needed = {A[k] for k in A}
    DS = {}
    for addr_ in needed:
        y = heavy_y[addr_]
        bits = [p for p in range(m) if (y >> p) & 1]
        acc = 0
        for T_ in combinations(bits, D):
            acc ^= xdb[T_]
        DS[addr_] = acc
    execs = junk = 0
    for s, v, zs in plan:
        S = sets[s]
        for z in zs:
            acc = 0
            for q in (z, z ^ v):
                for ei, E in enumerate(Es):
                    blk = DS[A[(ei, q)]]
                    pi = all(p in S for p in E)
                    if pi and H[(ei, q)]:
                        acc ^= blk
                    elif pi and blk:
                        junk += 1
            assert acc == xdb[S], ("protocol", m, D, s, z)
            execs += 1
    rep["protocol"] = {"ranks": len(rk), "masks_per_rank": masks, "executions": execs, "copies": wsim,
                       "masked_nonzero_junk_blocks": junk}
    return rep


def cf_query_exhaustive_chunked(m, D, zb=5):
    """cf_query_exhaustive with the executions (every valid rank s < C(m, D), every coin string z) evaluated 2^zb
    coin strings at a time: v = 1_S for the s-th D-subset in colex order and q2 = z XOR v on every execution; then
    the same independent exact scan over every valid rank with the coin strings 0 and 1^m.  Returns the number of
    functional executions."""
    c, s, z, v, q2 = cf_build_query(m, D)
    sets = colex_subsets(m, D)
    T = len(sets)
    Zc = 1 << zb
    E = T * Zc
    mask = (1 << E) - 1
    block = (1 << T) - 1
    rep = mask // block                     # lanes zz * T + t
    rankcol = {}
    for j, u in enumerate(s):
        rankcol[u] = sum(1 << t for t in range(T) if (t >> j) & 1) * rep
    want = [sum(1 << t for t, S in enumerate(sets) if p_ in S) * rep for p_ in range(m)]
    total = 0
    for z0 in range(0, 1 << m, Zc):
        cols = dict(rankcol)
        for p_, u in enumerate(z):
            cols[u] = sum(block << (zz * T) for zz in range(Zc) if ((z0 + zz) >> p_) & 1)
        val = _cf_eval_all(c, cols, mask)
        for p_ in range(m):
            assert _cf_lit_col(val, v[p_], mask) == want[p_], ("query state", m, D, p_)
            assert _cf_lit_col(val, q2[p_], mask) == cols[z[p_]] ^ want[p_], ("query q2", m, D, p_)
        total += E
        del val, cols
    E2 = 2 * T
    mask2 = (1 << E2) - 1
    cols2 = {}
    for j, u in enumerate(s):
        cols2[u] = sum(3 << (2 * t) for t in range(T) if (t >> j) & 1)
    odd = sum(2 << (2 * t) for t in range(T))
    for u in z:
        cols2[u] = odd
    assert not cf_find_removable(c, s + z, v + q2, m, cols=cols2, mask=mask2), ("query removable gate", m, D)
    return total


def native_points(grid_sizes=None, cap=None, w=W):
    return [cf_point(m, D, w) for m, D in CF_PARAMS]


# ============================================================================= Part II: split full download


# ----------------------------------------------------------------------------- gate builder
class SDCircuit:
    """Any function of <= 2 input bits is one gate; constants folded, identical gates merged."""

    def __init__(self):
        self.nodes = []          # ("in",) | ("g", table, a, b) | ("not", a)
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        self.inputs.append(len(self.nodes) - 1)
        return len(self.nodes) - 1

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        if self.nodes[a][0] == "not":
            return self.nodes[a][1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                g0, g1, w = f(consts[a], 0), f(consts[a], 1), b
            else:
                g0, g1, w = f(0, consts[b]), f(1, consts[b]), a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0b1100:                          # depends on one argument only
            return a
        if table == 0b1010:
            return b
        if table == 0b0011:
            return self.NOT(a)
        if table == 0b0101:
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a  as  a XOR (s AND (a XOR b)): 3 gates (reference_circuits.Circuit.MUX)."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def reachable(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            nd = self.nodes[v]
            if nd[0] == "g":
                stack += [u for u in nd[2:] if u >= 0]
            elif nd[0] == "not" and nd[1] >= 0:
                stack.append(nd[1])
        return seen

    def size(self, outputs):
        return sum(1 for v in self.reachable(outputs) if self.nodes[v][0] != "in")


def sd_eval_table(t, a, b, mask):
    out = 0
    if t & 1: out |= ~a & ~b
    if t & 2: out |= ~a & b
    if t & 4: out |= a & ~b
    if t & 8: out |= a & b
    return out & mask


def sd_evaluate_sliced(c, columns, outputs, mask, override=None):
    """Bit-sliced evaluation; columns maps input node -> int column.  override: {node: column}."""
    val = {ZERO: 0, ONE: mask}
    val.update(columns)
    for v, nd in enumerate(c.nodes):
        if override and v in override:
            val[v] = override[v]
            continue
        if nd[0] == "g":
            val[v] = sd_eval_table(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[v] = ~val[nd[1]] & mask
    return [val[o] for o in outputs], val


# ----------------------------------------------------------------------------- reconstruction circuit
def sd_build_mux_tree(c, items, t):
    """reference_circuits.build_mux_tree for 1-bit strings: select items[h] by index wires t (LSB first)."""
    items = list(items)
    level = 0
    while len(items) > 1:
        nxt = [c.MUX(t[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def sd_build_decoder(c, bits):
    """All 2^k minterms of bits (LSB first) as gates; for k = 1 the minterms are signed literals.

    Returns list of signed literals (wire, polarity) indexed by value b; for k >= 2 every polarity is +1.
    A k-bit decoder (k >= 2) splits bits into the low ceil(k/2) and high floor(k/2) bits, builds both
    sub-decoders, and ANDs every pair: minterm(b) = lo(b mod 2^ceil(k/2)) AND hi(b >> ceil(k/2)).  An AND
    of two signed literals is one gate whose truth table absorbs the polarities.
    """
    k = len(bits)
    if k == 1:
        return [(bits[0], 0), (bits[0], 1)]          # value 0 -> NOT x (polarity 0), value 1 -> x
    k1 = (k + 1) // 2
    lo = sd_build_decoder(c, bits[:k1])
    hi = sd_build_decoder(c, bits[k1:])
    out = []
    for b in range(1 << k):
        (u, pu), (v, pv) = lo[b & ((1 << k1) - 1)], hi[b >> k1]
        table = 1 << (2 * pu + pv)                   # f(x, y) = [x == pu and y == pv]
        out.append((c.gate(table, u, v), 1))
    return out


def sd_params_ok(n0, lam):
    if lam < 2 or n0 <= (1 << lam):
        return False
    R = -(-n0 // (1 << lam))
    rho = n0 - (R - 1) * (1 << lam)
    return rho >= 2


def sd_build_select(n0, lam):
    """Client reconstruction: from x = a_1 || a_2 (n0 wires) and the index (ell wires) output x_i.

    i = h * 2^lam + l.  L_b = [l = b] by the decoder; row value z_a = OR_{b} (L_b AND x[a 2^lam + b]) over the
    b with a 2^lam + b < n0 (an OR chain); output = mux tree over z_0 .. z_{R-1} indexed by h.
    """
    assert sd_params_ok(n0, lam)
    c = SDCircuit()
    x = [c.input() for _ in range(n0)]
    ell = max(1, (n0 - 1).bit_length())
    idx = [c.input() for _ in range(ell)]
    L = [u for (u, _) in sd_build_decoder(c, idx[:lam])]
    R = -(-n0 // (1 << lam))
    z = []
    for a in range(R):
        acc = None
        for b in range(1 << lam):
            u = a * (1 << lam) + b
            if u >= n0:
                break
            term = c.AND(L[b], x[u])
            acc = term if acc is None else c.OR(acc, term)
        z.append(acc)
    out = sd_build_mux_tree(c, z, idx[lam:])
    return c, x, idx, out


# ----------------------------------------------------------------------------- closed forms
def sd_Dec(k):
    return 0 if k == 1 else (1 << k) + sd_Dec((k + 1) // 2) + sd_Dec(k // 2)


def sd_GR(n0, lam):
    R = -(-n0 // (1 << lam))
    rho = n0 - (R - 1) * (1 << lam)
    return sd_Dec(lam) + (R - 1) * ((1 << (lam + 1)) - 1) + (2 * rho - 1) + 3 * (R - 1)


def sd_point(n0, lam):
    assert sd_params_ok(n0, lam)
    servers = []
    for S in ((n0 + 1) // 2, n0 // 2):
        Rj = -(-S // W)
        servers.append(dict(S=S, R=Rj, B=Rj, U=S, GA=0, GP=0, Cq=0, Ca=S))
    return dict(family="split-download", params=dict(n0=n0, lam=lam), n0=n0, servers=servers,
                GQ=0, GR=sd_GR(n0, lam), kc="perfect", kp="perfect")


SD_PARAMS = [(760531456, 15), (265079296, 14)]


def sd_native_points():
    return [sd_point(n0, lam) for n0, lam in SD_PARAMS]


# ----------------------------------------------------------------------------- small-case test
SD_SMALL_CASES = [(n0, lam) for lam in (2, 3) for n0 in range((1 << lam) + 1, 15) if sd_params_ok(n0, lam)] + [(18, 4)]
# larger cases: every index i < n0 against the databases 0, 1^n0, e_i, NOT e_i and 8 pseudo-random databases
SD_PATTERN_CASES = [(n0, lam) for lam in range(4, 8) for n0 in ((1 << lam) + 2, (1 << lam) * 3 - 1, (1 << lam) * 5)
                 if sd_params_ok(n0, lam)]


def _sd_exhaustive(n0, lam, odc=True):
    """Every database x in {0,1}^n0 and every index i < n0 (bit-sliced over (i, x))."""
    c, x, idx, out = sd_build_select(n0, lam)
    nx = 1 << n0
    ntot = n0 * nx
    mask = (1 << ntot) - 1
    cols = {}
    # column position p = i * 2^n0 + xv
    for u in range(n0):
        pat = 0
        for xv in range(nx):
            if (xv >> u) & 1:
                pat |= 1 << xv
        col = 0
        for i in range(n0):
            col |= pat << (i * nx)
        cols[x[u]] = col
    for bit, wv in enumerate(idx):
        col = 0
        for i in range(n0):
            if (i >> bit) & 1:
                col |= ((1 << nx) - 1) << (i * nx)
        cols[wv] = col
    expect = 0
    for i in range(n0):
        expect |= (cols[x[i]] >> (i * nx) & ((1 << nx) - 1)) << (i * nx)
    (got,), val = sd_evaluate_sliced(c, cols, [out], mask)
    assert got == expect, ("wrong output", n0, lam)
    reach = c.reachable([out])
    gates = [v for v in reach if c.nodes[v][0] != "in"]
    assert all(c.nodes[v][0] == "g" for v in gates), "unexpected NOT gate"
    assert len(gates) == sd_GR(n0, lam), ("count", n0, lam, len(gates), sd_GR(n0, lam))
    removable = []
    if odc:
        for g in gates:
            _, a, b = c.nodes[g][1:]
            for rep in (0, mask, val[a], ~val[a] & mask, val[b], ~val[b] & mask):
                (o2,), _ = sd_evaluate_sliced(c, cols, [out], mask, override={g: rep})
                if o2 == got:
                    removable.append(g)
                    break
    assert not removable, ("removable gates", n0, lam, removable)
    if odc:
        # stricter reviewer standard: no gate equals another existing non-descendant wire or its negation on all
        # valid executions
        cons = {v: [] for v in reach}
        for v in reach:
            if c.nodes[v][0] == "g":
                for u in c.nodes[v][2:]:
                    if u >= 0:
                        cons[u].append(v)
        byval = {}
        for v in reach:
            byval.setdefault(val[v], []).append(v)
        for g in gates:
            cands = [u for u in byval.get(val[g], []) + byval.get(~val[g] & mask, []) if u != g]
            if cands:
                desc, st = set(), [g]
                while st:
                    v = st.pop()
                    for y in cons[v]:
                        if y not in desc:
                            desc.add(y)
                            st.append(y)
                assert all(u in desc for u in cands), ("gate equals another wire", n0, lam, g)
    return n0 * nx


def _sd_patterns(n0, lam):
    c, x, idx, out = sd_build_select(n0, lam)
    ell = len(idx)
    seed = 0x9E3779B97F4A7C15
    rnd = []
    for _ in range(8):
        v = 0
        for u in range(n0):
            seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            v |= (seed >> 63) << u
        rnd.append(v)
    full = (1 << n0) - 1
    checks = 0
    for i in range(n0):
        dbs = [0, full, 1 << i, full ^ (1 << i)] + rnd
        nd = len(dbs)
        mask = (1 << nd) - 1
        cols = {x[u]: sum(((db >> u) & 1) << k for k, db in enumerate(dbs)) for u in range(n0)}
        for bit, wv in enumerate(idx):
            cols[wv] = mask if (i >> bit) & 1 else 0
        (got,), _ = sd_evaluate_sliced(c, cols, [out], mask)
        assert got == cols[x[i]], ("pattern check", n0, lam, i)
        checks += nd
    return checks


def sd_small_case_test(verbose=False):
    checked = 0
    for n0, lam in SD_SMALL_CASES:
        checked += _sd_exhaustive(n0, lam)
    pattern_checks = 0
    for n0, lam in SD_PATTERN_CASES:
        pattern_checks += _sd_patterns(n0, lam)
    # gate count of the built circuit against the closed form on a wider range (no exhaustive evaluation)
    counted = 0
    for lam in range(2, 9):
        for n0 in list(range((1 << lam) + 1, (1 << lam) * 6 + 3)) + [(1 << lam) * 37 + 5]:
            if sd_params_ok(n0, lam):
                c, x, idx, out = sd_build_select(n0, lam)
                assert c.size([out]) == sd_GR(n0, lam), (n0, lam)
                counted += 1
    # large-lam instances with the last-row lengths of the listed points (rho = 18944 at lam = 15, rho = 2560 at
    # lam = 14), plus a rho = 2 instance
    for n0, lam in [(3 * (1 << 15) + 18944, 15), (2 * (1 << 15) + 2, 15), (3 * (1 << 14) + 2560, 14)]:
        c, x, idx, out = sd_build_select(n0, lam)
        assert c.size([out]) == sd_GR(n0, lam), (n0, lam)
        counted += 1
    for n0, lam in SD_PARAMS:
        assert sd_params_ok(n0, lam)
    return {"exhaustive_cases": len(SD_SMALL_CASES), "exhaustive_executions": checked,
            "pattern_cases": len(SD_PATTERN_CASES), "pattern_executions": pattern_checks,
            "closed_form_count_checks": counted}

# ============================================================================= Part III: points and nominations
def fd_id(p):
    return "cm%dD%d" % (p["params"]["m"], p["params"]["D"])


def sd_id(p):
    return "sd_n%d_l%d" % (p["params"]["n0"], p["params"]["lam"])


def all_native_points():
    return [(fd_id(p), p) for p in native_points()] + [(sd_id(p), p) for p in sd_native_points()]


# (X id, a, Y id, b) at n = 10^9
NOMINATIONS = [("cm15D7", 4, "cm13D5", 4),
               ("cm11D5", 13, "cm12D5", 31),
               ("cm10D5", 89, "sd_n265079296_l14", 1),
               ("cm10D5", 29, "sd_n760531456_l15", 1)]


def nominations(n=10 ** 9):
    pts = dict(all_native_points())
    out = []
    for x, a, y, b in NOMINATIONS:
        assert a * pts[x]["n0"] + b * pts[y]["n0"] >= n
        out.append(dict(n=n, X=x, a=a, Y=y, b=b))
    return out


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "small_case_test":
        out = {"mode": mode, "passed": True, "checked_fd_query": small_case_test()}
        rows = branch_coverage_report()
        out["branches_covered"] = all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
        out["branch_coverage"] = rows
        out["checked_sd"] = sd_small_case_test()
        out["checked_cfd"] = cf_small_case_test()
        print(_json.dumps(out))
    elif mode == "large_case_test_cfd":
        print(_json.dumps({"mode": mode, "passed": True,
                           "checked": [cf_large_case_test(m, D) for m, D in CF_LARGE_CASES]}))
    elif mode == "size":
        k = int(req.get("k", 9))
        out = []
        for pid, p in all_native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": pid,
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        sums = [{"n": str(s["n"]), "x": s["X"], "a": str(s["a"]), "y": s["Y"], "b": str(s["b"])} for s in nominations()]
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "sums": sums}))
    else:
        raise ValueError("unknown mode: %r" % mode)


if __name__ == "__main__":
    _yukon_entrypoint()
