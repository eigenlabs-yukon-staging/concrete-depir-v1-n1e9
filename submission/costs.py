"""Cost script for the CGKS/BIM cube, weight-three symmetric and Boolean evaluation-neighbourhood DEPIR schemes.

Standard-library Python, exact integers, deterministic. Sections:
  1. Circuit builder (the challenge's reference circuit builder, rules.md rev 6.4, unchanged).
  2. Padding-free circuit builders used by the query circuits and table layouts.
  3. Scheme costs, native points, small-case test and the stdin/stdout JSON entrypoint.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt, prod


class _Namespace:
    """Gives the sections below their qualified names (rc.Circuit, cc.digits_clean) inside one file."""

    def __getattr__(self, name):
        try:
            return globals()[name]
        except KeyError:
            raise AttributeError(name) from None


rc = cc = _Namespace()

# ============================================================================ 1. circuit builder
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
        # Fold complementary inputs (x, NOT x) or (NOT x, x) to the single-wire function of x (reviewer dry-run F3 fix)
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


def divmod_constant(c, x, m):
    """Range-aware carry-delta restoring long division of x (wires, LSB first) by constant m >= 1.

    Output-level single-gate ODC-irredundant under {0, 1, a, ~a, b, ~b} (and zero absorbable NOTs)
    BY CONSTRUCTION over the full 2^len(x) domain for every len(x) >= 1 and m >= 1:
      - Strips trailing 2^k factor of m (wire-only).
      - For odd m_odd >= 3 with d = (m_odd - 1).bit_length(), each active step j uses the carry chain
        for xv + (2^w - m_odd) to produce ge = [xv >= m_odd] = q[j] and updates the remainder via
        the algebraic cancellation MUX(ge, xv[p], xv[p] ^ neg[p] ^ c_{p-1}) = xv[p] ^ (ge & (neg[p] ^ c_{p-1})),
        simplifying to xv[p] ^ ge at p = 0, at p >= (xmax - m_odd).bit_length() on the first active step,
        and at p = d - 1 on non-final steps (j > 0) whenever 3 * m_odd <= 2^(d + 1).
    Returns (quotient wires, remainder wires), quotient of len(x) bits, remainder of bit_length(m - 1) bits.
    Exact closed form D(n, m) for l = index_width(n), k = v_2(m), m_odd = m >> k, lh = l - k,
    d = (m_odd - 1).bit_length():
      0 if (m_odd == 1 or lh < d) else
      (2*d - 1 + max(0, ((1 << d) - 1 - m_odd).bit_length() - 1))
      + (lh - d) * (3*d - 1) - max(0, lh - d - 1) * int(3 * m_odd <= (1 << (d + 1))).
    """
    l = len(x)
    k = (m & -m).bit_length() - 1
    m_odd = m >> k
    if m_odd == 1:                                            # power of two: wiring only
        return x[k:] + [ZERO] * k, x[:k]
    if l <= k:
        return [ZERO] * l, x + [ZERO] * (k - l)
    x_hi = x[k:]
    lh = len(x_hi)
    d = (m_odd - 1).bit_length()
    small_m = (3 * m_odd <= (1 << (d + 1)))
    r, rmax = [], 0                                           # partial remainder wires and upper bound
    q_hi = [ZERO] * lh
    for j in range(lh - 1, -1, -1):
        xv = [x_hi[j]] + r                                    # 2R + x_j
        xmax = 2 * rmax + 1
        if xmax < m_odd:                                      # cannot reach m_odd yet: q_j = 0
            r, rmax = xv, xmax
            continue
        w_diff = (xmax - m_odd).bit_length()
        w_xv = len(xv)
        neg_w = (1 << w_xv) - m_odd                           # carry out of bit w_xv - 1 is [xv >= m_odd]
        carry = ZERO
        carries = [ZERO] * w_xv
        for p in range(w_xv):
            carries[p] = carry
            kb = (neg_w >> p) & 1
            xp = xv[p]
            carry = c.AND(xp, carry) if kb == 0 else c.OR(xp, carry)
        ge = carry
        q_hi[j] = ge
        new_r = []
        for p in range(d):
            if p == 0 or p >= w_diff or (j > 0 and p == d - 1 and small_m):
                new_r.append(c.XOR(xv[p], ge))
            else:
                kb = (neg_w >> p) & 1
                cp = carries[p]
                # ge & (~cp) is table 0b0100; ge & cp is table 0b1000
                delta = c.gate(0b0100 if kb else 0b1000, ge, cp)
                new_r.append(c.XOR(xv[p], delta))
        r = new_r
        rmax = m_odd - 1
    r = r + [ZERO] * (d - len(r))
    return q_hi + [ZERO] * k, x[:k] + r[:d]


def index_width(n):
    return max(1, (n - 1).bit_length())


def D(n, m):
    """Gates to compute floor(i / m) and i mod m for i < 2^index_width(n)."""
    c = Circuit()
    x = [c.input() for _ in range(index_width(n))]
    q, r = divmod_constant(c, x, m)
    return c.size(q + r)


def E(n, m):
    """Gates to compute (i - m) mod 2^l and [i >= m] for i < 2^l, l = index_width(n)."""
    c = Circuit()
    l = index_width(n)
    x = [c.input() for _ in range(l)]
    out, ge = add_constant(c, x, (1 << l) - (m % (1 << l)), l)
    if m >= (1 << l):
        ge = ZERO
    elif m == 0:
        ge = ONE
    return c.size(out + [ge])


def M(k, l):
    """Gates to select one of k strings of l bits by a binary index: a tree of k - 1 multiplexers per bit."""
    return 3 * (k - 1) * l


def build_mux_tree(c, strings, t):
    """Reference construction for M: select strings[t] using index wires t (LSB first)."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


MOVED = [[sum(((table >> (2 * (x ^ na) + (y ^ nb))) & 1) << (2 * x + y)
              for x in (0, 1) for y in (0, 1))
          for na in (0, 1) for nb in (0, 1)] for table in range(16)]


SWAPPED = [sum(((table >> (2 * y + x)) & 1) << (2 * x + y)
               for x in (0, 1) for y in (0, 1)) for table in range(16)]


ODC_SWEEP_LIMIT = 50000


def _eval_g_mask(t, a, b_, mask):
    out = 0
    if t & 1:
        out |= (~a) & (~b_)
    if t & 2:
        out |= (~a) & b_
    if t & 4:
        out |= a & (~b_)
    if t & 8:
        out |= a & b_
    return out & mask


def prune_odc_valid(rc, circuit, out_lits, capacity, n_in):
    mask = (1 << capacity) - 1
    in_cols = []
    for b in range(n_in):
        period = 1 << (b + 1)
        if period >= capacity:
            mm = ((1 << max(0, capacity - (1 << b))) - 1) << (1 << b) if capacity > (1 << b) else 0
        else:
            pat = ((1 << (1 << b)) - 1) << (1 << b)
            plen = period
            while plen < capacity:
                pat |= pat << plen
                plen <<= 1
            mm = pat & mask
        in_cols.append(mm)

    use_pre = (capacity > 256)
    if use_pre:
        pre_set = set(range(64)) | set(range(capacity - 64, capacity))
        h = 1234567
        while len(pre_set) < 256:
            h = (h * 1103515245 + 12345) & 0x7FFFFFFF
            pre_set.add(h % capacity)
        pre_idx = sorted(pre_set)
        pre_mask = (1 << len(pre_idx)) - 1
        pre_cols = []
        for b in range(n_in):
            col = 0
            for si, iv in enumerate(pre_idx):
                if (iv >> b) & 1:
                    col |= 1 << si
            pre_cols.append(col)

    def rebuild_with_sub(c_in, cur_lits, repl_map):
        nc = rc.Circuit()
        ns = [nc.input() for _ in range(n_in)]
        ZERO_L, ONE_L = (rc.ZERO, 0), (rc.ZERO, 1)

        def emit_g(tbl, a_lit, b_lit):
            wa, na = a_lit
            wb, nb = b_lit
            tbl = MOVED[tbl][2 * na + nb]
            if wa == rc.ZERO and wb == rc.ZERO:
                return ONE_L if (tbl & 1) else ZERO_L
            if wa == rc.ZERO:
                g0, g1 = tbl & 1, (tbl >> 1) & 1
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
            if wb == rc.ZERO:
                g0, g1 = tbl & 1, (tbl >> 2) & 1
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
            if wa == wb:
                g0, g1 = tbl & 1, (tbl >> 3) & 1
                return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
            if wa > wb:
                wa, wb = wb, wa
                tbl = SWAPPED[tbl]
            if tbl == 0:
                return ZERO_L
            if tbl == 15:
                return ONE_L
            if tbl == 0b1100:
                return (wa, 0)
            if tbl == 0b0011:
                return (wa, 1)
            if tbl == 0b1010:
                return (wb, 0)
            if tbl == 0b0101:
                return (wb, 1)
            if tbl & 1:
                return (nc.gate(tbl ^ 15, wa, wb), 1)
            return (nc.gate(tbl, wa, wb), 0)

        img = {rc.ZERO: ZERO_L, rc.ONE: ONE_L}
        in_i = 0
        for idx, nd in enumerate(c_in.nodes):
            if idx in repl_map:
                rw, rn = repl_map[idx]
                tw, tn = img[rw]
                img[idx] = (tw, tn ^ rn)
                continue
            if nd[0] == 'in':
                img[idx] = (ns[in_i], 0)
                in_i += 1
            elif nd[0] == 'not':
                tw, tn = img[nd[1]]
                img[idx] = (tw, 1 ^ tn)
            else:
                img[idx] = emit_g(nd[1], img[nd[2]], img[nd[3]])

        new_outs = [(img[w][0], img[w][1] ^ ng) for w, ng in cur_lits]
        reach = set()
        stk = [w for w, _ in new_outs if w >= 0]
        while stk:
            u = stk.pop()
            if u < 0 or u in reach:
                continue
            reach.add(u)
            nd = nc.nodes[u]
            if nd[0] == 'g':
                stk.extend((nd[2], nd[3]))
        fc = rc.Circuit()
        fs = [fc.input() for _ in range(n_in)]
        fmp = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        in_i = 0
        for idx, nd in enumerate(nc.nodes):
            if nd[0] == 'in':
                fmp[idx] = fs[in_i]
                in_i += 1
            elif idx not in reach:
                continue
            else:
                fmp[idx] = fc.gate(nd[1], fmp[nd[2]], fmp[nd[3]])
        f_outs = [(fmp[w], ng) for w, ng in new_outs]
        return fc, f_outs

    cur_c, cur_outs = rebuild_with_sub(circuit, out_lits, {})
    while True:
        nodes = list(cur_c.nodes)
        n_nodes = len(nodes)
        live_outs = [w for w, _ in cur_outs if w >= 0]
        if n_nodes <= n_in or not live_outs:
            break
        consumers = [[] for _ in range(n_nodes)]
        for idx in range(n_in, n_nodes):
            _, _, a, b_ = nodes[idx]
            consumers[a].append(idx)
            consumers[b_].append(idx)
        desc_sets = [set() for _ in range(n_nodes)]
        for idx in range(n_nodes - 1, n_in - 1, -1):
            ds = set(consumers[idx])
            for ch in consumers[idx]:
                ds |= desc_sets[ch]
            desc_sets[idx] = ds

        val = [0] * n_nodes
        for b in range(n_in):
            val[b] = in_cols[b]
        for idx in range(n_in, n_nodes):
            _, t, a, b_ = nodes[idx]
            val[idx] = _eval_g_mask(t, val[a], val[b_], mask)

        if use_pre:
            pval = [0] * n_nodes
            for b in range(n_in):
                pval[b] = pre_cols[b]
            for idx in range(n_in, n_nodes):
                _, t, a, b_ = nodes[idx]
                pval[idx] = _eval_g_mask(t, pval[a], pval[b_], pre_mask)

        def eval_node_in(nd, arr, msk):
            op = nd[0]
            if op == 'g':
                return _eval_g_mask(nd[1], arr[nd[2]], arr[nd[3]], msk)
            if op == 'w':
                return ((~arr[nd[1]]) & msk) if nd[2] else arr[nd[1]]
            if op == 'c':
                return msk if nd[1] else 0
            return 0

        repl_map = {}
        for g in range(n_nodes - 1, n_in - 1, -1):
            ds = sorted(desc_sets[g])
            routs = [w for w in live_outs if w == g or w in desc_sets[g]]
            _, _, a, b_ = nodes[g]
            if use_pre:
                vg = pval[g]
                mod = {g: (~vg) & pre_mask}
                for u in ds:
                    nd = nodes[u]
                    if nd[0] == 'g':
                        nv = _eval_g_mask(nd[1], mod.get(nd[2], pval[nd[2]]), mod.get(nd[3], pval[nd[3]]), pre_mask)
                    elif nd[0] == 'w':
                        uv = mod.get(nd[1], pval[nd[1]])
                        nv = ((~uv) & pre_mask) if nd[2] else uv
                    else:
                        continue
                    if nv != pval[u]:
                        mod[u] = nv
                pobs = 0
                for w in routs:
                    mv = mod.get(w, pval[w])
                    if mv != pval[w]:
                        pobs |= mv ^ pval[w]
                va, vb = pval[a], pval[b_]
                cands = []
                if (vg & pobs) == 0:
                    cands.append((rc.ZERO, 0))
                if (((~vg) & pre_mask) & pobs) == 0:
                    cands.append((rc.ZERO, 1))
                if ((vg ^ va) & pobs) == 0:
                    cands.append((a, 0))
                if ((vg ^ ((~va) & pre_mask)) & pobs) == 0:
                    cands.append((a, 1))
                if ((vg ^ vb) & pobs) == 0:
                    cands.append((b_, 0))
                if ((vg ^ ((~vb) & pre_mask)) & pobs) == 0:
                    cands.append((b_, 1))
                if not cands:
                    continue
            else:
                cands = [(rc.ZERO, 0), (rc.ZERO, 1), (a, 0), (a, 1), (b_, 0), (b_, 1)]

            vg = val[g]
            mod = {g: (~vg) & mask}
            for u in ds:
                nd = nodes[u]
                if nd[0] == 'g':
                    nv = _eval_g_mask(nd[1], mod.get(nd[2], val[nd[2]]), mod.get(nd[3], val[nd[3]]), mask)
                elif nd[0] == 'w':
                    uv = mod.get(nd[1], val[nd[1]])
                    nv = ((~uv) & mask) if nd[2] else uv
                else:
                    continue
                if nv != val[u]:
                    mod[u] = nv
            obs = 0
            for w in routs:
                mv = mod.get(w, val[w])
                if mv != val[w]:
                    obs |= mv ^ val[w]
            hit = None
            for rw, rn in cands:
                rbits = (mask if rn else 0) if rw == rc.ZERO else (((~val[rw]) & mask) if rn else val[rw])
                if ((vg ^ rbits) & obs) == 0:
                    hit = (rw, rn, rbits)
                    break
            if hit is not None:
                rw, rn, rbits = hit
                repl_map[g] = (rw, rn)
                nodes[g] = ('c', rn) if rw == rc.ZERO else ('w', rw, rn)
                val[g] = rbits
                for u in ds:
                    val[u] = eval_node_in(nodes[u], val, mask)
                if use_pre:
                    pval[g] = (pre_mask if rn else 0) if rw == rc.ZERO else (((~pval[rw]) & pre_mask) if rn else pval[rw])
                    for u in ds:
                        pval[u] = eval_node_in(nodes[u], pval, pre_mask)
        if not repl_map:
            break
        cur_c, cur_outs = rebuild_with_sub(cur_c, cur_outs, repl_map)
        dedup_val = [0] * len(cur_c.nodes)
        for b in range(n_in):
            dedup_val[b] = in_cols[b]
        by_v = {0: (rc.ZERO, 0), mask: (rc.ZERO, 1)}
        for b in range(n_in):
            by_v.setdefault(in_cols[b], (b, 0))
        dedup_map = {}
        for idx in range(n_in, len(cur_c.nodes)):
            _, t, a, b_ = cur_c.nodes[idx]
            vv = _eval_g_mask(t, dedup_val[a], dedup_val[b_], mask)
            dedup_val[idx] = vv
            if vv in by_v:
                dedup_map[idx] = by_v[vv]
            elif (mask ^ vv) in by_v:
                pw, pn = by_v[mask ^ vv]
                dedup_map[idx] = (pw, 1 ^ pn)
            else:
                by_v[vv] = (idx, 0)
        if dedup_map:
            cur_c, cur_outs = rebuild_with_sub(cur_c, cur_outs, dedup_map)
    out_negs = {}
    for w, ng in cur_outs:
        if w >= n_in:
            out_negs.setdefault(w, set()).add(ng)
    flip_set = {w for w, ngs in out_negs.items() if ngs == {1} and cur_c.nodes[w][0] == 'g'}
    if flip_set:
        pc = rc.Circuit()
        ps = [pc.input() for _ in range(n_in)]
        pmp = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        in_i = 0
        for idx, nd in enumerate(cur_c.nodes):
            if nd[0] == 'in':
                pmp[idx] = ps[in_i]
                in_i += 1
            else:
                tbl, a, b_ = nd[1], nd[2], nd[3]
                na = 1 if a in flip_set else 0
                nb = 1 if b_ in flip_set else 0
                tbl = MOVED[tbl][2 * na + nb]
                if idx in flip_set:
                    tbl ^= 15
                pmp[idx] = pc.gate(tbl, pmp[a], pmp[b_])
        cur_c = pc
        cur_outs = [(pmp[w], 0 if w in flip_set else ng) for w, ng in cur_outs]
    return cur_c, cur_outs, cur_c.size([w for w, _ in cur_outs if w >= 0])


def sweep_exact_valid(rc, circuit, outputs, capacity, n_in, negated_outputs_free=True):
    full = (1 << capacity) - 1
    in_masks = []
    for b in range(n_in):
        period = 1 << (b + 1)
        if period >= capacity:
            mm = ((1 << max(0, capacity - (1 << b))) - 1) << (1 << b) if capacity > (1 << b) else 0
        else:
            pat = ((1 << (1 << b)) - 1) << (1 << b)
            plen = period
            while plen < capacity:
                pat |= pat << plen
                plen <<= 1
            mm = pat & full
        in_masks.append(mm)

    new = rc.Circuit()
    image = {rc.ZERO: (rc.ZERO, 0), rc.ONE: (rc.ONE, 0)}
    tv = {rc.ZERO: 0, rc.ONE: full}
    by_tv = {0: (rc.ZERO, 0), full: (rc.ONE, 0)}

    in_idx = 0
    for idx, node in enumerate(circuit.nodes):
        if node[0] == 'in':
            w = new.input()
            m = in_masks[in_idx]
            in_idx += 1
            tv[w] = m
            if m in by_tv:
                image[idx] = by_tv[m]
            elif (full ^ m) in by_tv:
                pw, pn = by_tv[full ^ m]
                image[idx] = (pw, 1 - pn)
            else:
                image[idx] = (w, 0)
                by_tv[m] = (w, 0)
        elif node[0] == 'not':
            w, neg = image[node[1]]
            image[idx] = (w, 1 - neg)
        else:
            table, left, right = node[1:]
            (a, na), (b, nb) = image[left], image[right]
            moved = MOVED[table][2 * na + nb]
            va, vb = tv[a], tv[b]
            res = 0
            if moved & 1:
                res |= (full ^ va) & (full ^ vb)
            if moved & 2:
                res |= (full ^ va) & vb
            if moved & 4:
                res |= va & (full ^ vb)
            if moved & 8:
                res |= va & vb
            if res in by_tv:
                image[idx] = by_tv[res]
                continue
            if (full ^ res) in by_tv:
                pw, pn = by_tv[full ^ res]
                image[idx] = (pw, 1 - pn)
                continue
            assert a >= 0 and b >= 0 and a != b
            if a > b:
                a, b, moved = b, a, SWAPPED[moved]
            key = ('g', moved, a, b)
            if key not in new.memo:
                new.nodes.append(key)
                new.memo[key] = len(new.nodes) - 1
            nw = new.memo[key]
            tv[nw] = res
            by_tv[res] = (nw, 0)
            image[idx] = (nw, 0)

    out_lits = [image[wire] for wire in outputs]
    if capacity <= ODC_SWEEP_LIMIT and n_in > 0:
        new, out_lits, _ = prune_odc_valid(rc, new, out_lits, capacity, n_in)
    wires = []
    for target, negated in out_lits:
        wires.append((target, negated) if negated_outputs_free else (new.NOT(target) if negated else target))
    live = [w[0] if negated_outputs_free else w for w in wires]
    return new, wires, new.size(live)


def stripes_of(length, block):
    full, tail = divmod(length, block)
    if full:
        yield block, full
    while tail:
        stripe = tail & -tail
        yield stripe, 1
        tail -= stripe


def decoder_full_cost(bits):
    return 0 if bits <= 1 else (2 << bits) - 4


def decoder_nonzero_cost(bits):
    assert bits >= 1
    return 0 if bits == 1 else (2 << bits) - 5


def decoder_diag_cost(bits):
    assert bits >= 3
    return (2 << bits) - bits - 6


def build_decoder_full(rc, circuit, bits):
    k = len(bits)
    assert k >= 1
    if k == 1:
        return [(bits[0], 1), (bits[0], 0)]
    b0, b1 = bits[0], bits[1]
    row = [(circuit.gate(0b0001, b1, b0), 0),
           (circuit.gate(0b0010, b1, b0), 0),
           (circuit.gate(0b0100, b1, b0), 0),
           (circuit.gate(0b1000, b1, b0), 0)]
    for b in bits[2:]:
        nxt = []
        for w, _ in row:
            nxt.append((circuit.gate(0b0100, w, b), 0))
        for w, _ in row:
            nxt.append((circuit.gate(0b1000, w, b), 0))
        row = nxt
    return row


def build_decoder_nonzero(rc, circuit, bits):
    k = len(bits)
    assert k >= 1
    if k == 1:
        return {1: (bits[0], 0)}
    if k == 2:
        b0, b1 = bits[0], bits[1]
        return {1: (circuit.gate(0b0010, b1, b0), 0),
                2: (circuit.gate(0b0100, b1, b0), 0),
                3: (circuit.gate(0b1000, b1, b0), 0)}
    prev = build_decoder_full(rc, circuit, bits[:-1])
    last = bits[-1]
    out = {}
    for m, (w, _) in enumerate(prev):
        if m != 0:
            out[m] = (circuit.gate(0b0100, w, last), 0)
        out[m | (1 << (k - 1))] = (circuit.gate(0b1000, w, last), 0)
    return out


def build_decoder_diag(rc, circuit, bits):
    k = len(bits)
    assert k >= 3
    if k == 3:
        prev = build_decoder_nonzero(rc, circuit, bits[:2])
        last = bits[2]
        return {
            0b011: (circuit.gate(0b0100, prev[3][0], last), 0),
            0b101: (circuit.gate(0b1000, prev[1][0], last), 0),
            0b110: (circuit.gate(0b1000, prev[2][0], last), 0),
            0b111: (circuit.gate(0b1000, prev[3][0], last), 0),
        }
    base = build_decoder_full(rc, circuit, bits[:-2])
    b_pen, b_last = bits[-2], bits[-1]
    pen = {}
    for m, (w, _) in enumerate(base):
        if m != 0:
            pen[m] = circuit.gate(0b0100, w, b_pen)
        pen[m | (1 << (k - 2))] = circuit.gate(0b1000, w, b_pen)
    out = {}
    for m, w in pen.items():
        if m.bit_count() >= 2:
            out[m] = (circuit.gate(0b0100, w, b_last), 0)
        if m.bit_count() >= 1:
            out[m | (1 << (k - 1))] = (circuit.gate(0b1000, w, b_last), 0)
    return out


class CleanLayout:

    def __init__(self, block):
        self.block = block
        self.storage = 0
        self.dynamic = 0
        self.static = 0
        self.logic = 0
        self._chunk_reqs = {}

    def _note_chunk(self, group_key, chunk_count, bits, full_low=0, need_nonzero=False, need_diag=False):
        prev = self._chunk_reqs.get(group_key)
        if prev is None:
            self._chunk_reqs[group_key] = [chunk_count, bits, full_low, need_nonzero, need_diag]
        else:
            assert prev[0] == chunk_count and prev[1] == bits
            if full_low > prev[2]:
                prev[2] = full_low
            if need_nonzero:
                prev[3] = True
            if need_diag:
                prev[4] = True

    def add_tile_class(self, length, chunk_specs, tile_count, min_weight=1):
        if not tile_count or not length:
            return
        chunk_specs = tuple(sorted(chunk_specs, key=lambda spec: -spec[2]))
        chunk_bits = tuple(spec[2] for spec in chunk_specs)
        total_bits = sum(chunk_bits)
        if min_weight == 2:
            assert len(chunk_bits) == 1 and chunk_bits[0] >= 3
            max_safe = chunk_bits[0] - 2
        else:
            max_safe = sum(b - 1 for b in chunk_bits)

        max_multi_dyn = None
        used_static_multi = False

        for stripe, repeat in stripes_of(length, self.block):
            amount = tile_count * repeat
            if stripe == self.block:
                self.storage += amount * (stripe << total_bits)
                self.dynamic += amount
                continue

            low_need = width(self.block // stripe)
            if low_need <= max_safe:
                self.storage += amount * (stripe << total_bits)
                self.dynamic += amount
                self.logic += amount * stripe * ((2 << low_need) - 1)
                low0 = min(low_need, chunk_bits[0] - min_weight)
                g0, gc0, b0 = chunk_specs[0]
                self._note_chunk(g0, gc0, b0, full_low=low0)
                if low_need > low0:
                    if max_multi_dyn is None or low_need > max_multi_dyn[0]:
                        max_multi_dyn = (low_need, low0)
            else:
                if min_weight == 2:
                    m_rows = nonsingle(chunk_bits[0])
                    g0, gc0, b0 = chunk_specs[0]
                    self._note_chunk(g0, gc0, b0, need_diag=True)
                else:
                    m_rows = prod((1 << b) - 1 for b in chunk_bits)
                    for gk, gc, b in chunk_specs:
                        self._note_chunk(gk, gc, b, need_nonzero=True)
                    if len(chunk_specs) >= 2:
                        used_static_multi = True
                self.storage += amount * stripe * m_rows
                self.static += amount * stripe * m_rows
                self.logic += amount * stripe * (2 * m_rows - 1)

        if max_multi_dyn is not None:
            low_need, low0 = max_multi_dyn
            ext = decoder_full_cost(low_need) if low0 == 0 else ((2 << low_need) - (2 << low0))
            self.logic += tile_count * ext

        if used_static_multi:
            acc = (1 << chunk_bits[0]) - 1
            prod_gates = 0
            for b in chunk_bits[1:]:
                acc *= (1 << b) - 1
                prod_gates += acc
            self.logic += tile_count * prod_gates

    def decoder_gates(self):
        total = 0
        for chunk_count, bits, max_full_low, need_nonzero, need_diag in self._chunk_reqs.values():
            if need_nonzero:
                cost = decoder_nonzero_cost(bits)
            elif need_diag:
                cost = decoder_diag_cost(bits) + int(max_full_low == bits - 1)
            else:
                cost = decoder_full_cost(max_full_low)
            total += chunk_count * cost
        return total

    def prefix_shared(self, group_key):
        req = self._chunk_reqs.get(group_key)
        if req is None:
            return 0
        _, bits, full_low, need_nonzero, _ = req
        if need_nonzero and bits >= 2:
            return 2 * bits - 3
        return 2 * (full_low - 1) if full_low >= 2 else 0

    def pair_flag(self, group_key):
        req = self._chunk_reqs.get(group_key)
        if req is None:
            return 0
        _, bits, full_low, need_nonzero, _ = req
        return int((need_nonzero and bits >= 2) or full_low >= 2)

    def finish(self):
        reads = self.dynamic + ceil_div(self.static, self.block)
        used = self.dynamic * self.block + self.static
        return self.storage, reads, used, self.logic + self.decoder_gates()


def _or_range(a, b):
    return a if a == b else a | b | ((1 << (a ^ b).bit_length()) - 1)


def _lit_ops(rc, c):
    ZERO_L, ONE_L = (rc.ZERO, 0), (rc.ZERO, 1)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = MOVED[table][2]
        if nb:
            table = MOVED[table][1]
        if wa == rc.ZERO and wb == rc.ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == rc.ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == rc.ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = SWAPPED[table]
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

    return ZERO_L, ONE_L, lgate


def build_clean_mux_tree(rc, circuit, rows, controls):
    if not controls:
        return list(rows[0])
    low = len(controls)
    assert len(rows) == (1 << low)
    if low == 1:
        s0 = controls[0]
        return [circuit.XOR(a, circuit.AND(s0, circuit.XOR(a, b))) for a, b in zip(rows[0], rows[1])]
    flags = build_decoder_full(rc, circuit, controls)
    width_row = len(rows[0])
    out = []
    for col in range(width_row):
        acc = rc.ZERO
        for row, (fw, fneg) in zip(rows, flags):
            term = circuit.gate(0b0010, fw, row[col]) if fneg else circuit.AND(fw, row[col])
            acc = circuit.XOR(acc, term)
        out.append(acc)
    return out


def clean_striped_select(rc, circuit, rows, mask_chunks, block, read_fn, scan_fn, min_weight=1):
    length = len(rows[0])
    n_chunks = len(mask_chunks)
    chunk_bits = [len(ch) for ch in mask_chunks]
    total_bits = sum(chunk_bits)
    assert len(rows) == (1 << total_bits)
    offsets = []
    pos = 0
    for b in chunk_bits:
        offsets.append(list(range(pos, pos + b)))
        pos += b
    order = sorted(range(n_chunks), key=lambda i: -chunk_bits[i])
    max_safe = (chunk_bits[order[0]] - 2) if min_weight == 2 else sum(b - 1 for b in chunk_bits)
    safe_bit_indices = []
    for ci in order:
        take = chunk_bits[ci] - (2 if min_weight == 2 else 1)
        safe_bit_indices.extend(offsets[ci][:take])
    all_masks_flat = [w for ch in mask_chunks for w in ch]

    result = []
    col = 0
    for stripe, repeat in stripes_of(length, block):
        for _ in range(repeat):
            if stripe == block:
                data = [wire for row in rows for wire in row[col:col + stripe]]
                result.extend(read_fn(all_masks_flat, data))
            else:
                low_need = width(block // stripe)
                if low_need <= max_safe:
                    lo_idx = safe_bit_indices[:low_need]
                    lo_set = set(lo_idx)
                    hi_idx = [i for i in range(total_bits) if i not in lo_set]
                    perm_data = []
                    for hi_v in range(1 << len(hi_idx)):
                        base_idx = 0
                        for k, bi in enumerate(hi_idx):
                            if (hi_v >> k) & 1:
                                base_idx |= 1 << bi
                        for lo_v in range(1 << low_need):
                            r_idx = base_idx
                            for k, bi in enumerate(lo_idx):
                                if (lo_v >> k) & 1:
                                    r_idx |= 1 << bi
                            perm_data.extend(rows[r_idx][col:col + stripe])
                    addr_wires = [all_masks_flat[bi] for bi in hi_idx]
                    lo_wires = [all_masks_flat[bi] for bi in lo_idx]
                    wires = read_fn(addr_wires, perm_data)
                    choices = [wires[p:p + stripe] for p in range(0, len(wires), stripe)]
                    result.extend(build_clean_mux_tree(rc, circuit, choices, lo_wires))
                else:
                    if min_weight == 2:
                        assert n_chunks == 1
                        b0 = chunk_bits[0]
                        fmap = build_decoder_diag(rc, circuit, mask_chunks[0])
                        valid_indices = sorted(fmap.keys())
                        flags = [fmap[k] for k in valid_indices]
                    else:
                        dec_maps = [build_decoder_nonzero(rc, circuit, mask_chunks[ci]) for ci in order]
                        cur_items = [(0, (rc.ONE, 0))]
                        for ci, fmap in zip(order, dec_maps):
                            shift = offsets[ci][0]
                            nxt = []
                            for r_acc, (fw_acc, _) in cur_items:
                                for mv in sorted(fmap.keys()):
                                    fw_m, _ = fmap[mv]
                                    fw = fw_m if fw_acc == rc.ONE else circuit.AND(fw_acc, fw_m)
                                    nxt.append((r_acc | (mv << shift), (fw, 0)))
                            cur_items = nxt
                        valid_indices = [r_i for r_i, _ in cur_items]
                        flags = [fl for _, fl in cur_items]
                    data = [wire for r_i in valid_indices for wire in rows[r_i][col:col + stripe]]
                    wires = scan_fn(data)
                    choices = [wires[p:p + stripe] for p in range(0, len(wires), stripe)]
                    for c_off in range(stripe):
                        acc = rc.ZERO
                        for row_c, (fw, fneg) in zip(choices, flags):
                            term = circuit.gate(0b0010, fw, row_c[c_off]) if fneg else circuit.AND(fw, row_c[c_off])
                            acc = circuit.XOR(acc, term)
                        result.append(acc)
            col += stripe
    return result


def decode_clean_size(count):
    if count <= 1:
        return 0
    if count in (2, 3):
        return 1
    if count >= 5 and ((count - 1) & (count - 2)) == 0:
        return 2 * count - 5
    return 2 * count - 4


def decode_clean(rc, c, digit, count, prebuilt=None):
    if count <= 1:
        return [rc.ONE][:count]
    if count == 2:
        return [c.NOT(digit[0]), digit[0]]
    ZERO_L, ONE_L, lgate = _lit_ops(rc, c)
    if count == 3:
        b0, b1 = (digit[0], 0), (digit[1], 0)
        return [lgate(0b0001, b1, b0, allow_neg_out=False)[0], digit[0], digit[1]]
    w = (count - 1).bit_length()
    h = 1 << (w - 1)
    r = count - h
    b0, b1 = (digit[0], 0), (digit[1], 0)
    if w == 2:
        lits = [lgate(0b0001, b1, b0, allow_neg_out=False),
                lgate(0b0010, b1, b0, allow_neg_out=False),
                lgate(0b0100, b1, b0, allow_neg_out=False),
                lgate(0b1000, b1, b0, allow_neg_out=False)]
        return [wi for wi, _ in lits]
    prev = [lgate(0b0001, b1, b0, allow_neg_out=(w > 3)),
            lgate(0b0010, b1, b0, allow_neg_out=(w > 3)),
            lgate(0b0100, b1, b0, allow_neg_out=(w > 3)),
            lgate(0b1000, b1, b0, allow_neg_out=(w > 3))]
    for p in range(2, w - 1):
        bp = (digit[p], 0)
        allow_neg = (p < w - 2) or (r == h)
        prev = ([lgate(0b0100, f, bp, allow_neg_out=allow_neg) for f in prev] +
                [lgate(0b1000, f, bp, allow_neg_out=allow_neg) for f in prev])
    bk = (digit[w - 1], 0)
    pb = prebuilt or {}
    lo_out = [((pb[v], 0) if v in pb else lgate(0b0100, prev[v], bk, allow_neg_out=False)) for v in range(r)] + prev[r:]
    if r == 1:
        hi_out = [bk]
    else:
        hi_out = [((pb[h + v], 0) if (h + v) in pb else lgate(0b1000, prev[v], bk, allow_neg_out=False)) for v in range(r)]
    return [wi if ng == 0 else c.NOT(wi) for wi, ng in lo_out + hi_out]


def divide_clean(rc, c, wires, divisor, quotient_bits, cap=None):
    w = (divisor - 1).bit_length()
    if divisor & (divisor - 1) == 0:
        q_part = wires[w:w + quotient_bits]
        r_part = [wi if not isinstance(wi, tuple) else (wi[0] if wi[1] == 0 else c.NOT(wi[0])) for wi in wires[:w]]
        return q_part, r_part
    tz = (divisor & -divisor).bit_length() - 1
    if tz > 0:
        bound_all = min(cap if cap is not None else (1 << len(wires)), 1 << len(wires))
        r_lo = [wi if not isinstance(wi, tuple) else (wi[0] if wi[1] == 0 else c.NOT(wi[0])) for wi in wires[:tz]]
        q_hi, r_hi = divide_clean(rc, c, wires[tz:], divisor >> tz, quotient_bits, cap=ceil_div(bound_all, 1 << tz))
        return q_hi, r_lo + r_hi
    l = len(wires)
    d = w
    bound = min(cap if cap is not None else (1 << l), 1 << l)
    has_lits = any(isinstance(wi, tuple) for wi in wires)
    def _build_divider_body(tc, twires):
        ZERO_L, ONE_L, lgate = _lit_ops(rc, tc)
        small_m = (3 * divisor <= (1 << (d + 1)))
        r_cur, rmax = [], 0
        q_cur = [ZERO_L] * l
        for j in range(l - 1, -1, -1):
            wj = twires[j] if isinstance(twires[j], tuple) else (twires[j], 0)
            xv = [wj] + r_cur
            xmax = min(2 * rmax + 1, (bound - 1) >> j)
            if xmax < divisor:
                r_cur, rmax = xv, xmax
                continue
            w_diff = (xmax - divisor).bit_length()
            w_xv = len(xv)
            neg_w = (1 << w_xv) - divisor
            carry = ZERO_L
            carries = [ZERO_L] * w_xv
            for p in range(w_xv):
                carries[p] = carry
                kb = (neg_w >> p) & 1
                xp = xv[p]
                carry = lgate(0b1110 if kb else 0b1000, xp, carry, allow_neg_out=(p < w_xv - 1))
            ge = carry
            q_cur[j] = ge
            new_r = []
            is_last = (j == 0)
            pre_or = _or_range(divisor, xmax)
            for p in range(d):
                if p == 0:
                    new_r.append(lgate(0b0110, xv[0], ge, allow_neg_out=not is_last))
                elif p >= w_diff:
                    if not ((pre_or >> p) & 1):
                        new_r.append(xv[p])
                    else:
                        new_r.append(lgate(0b0100, xv[p], ge, allow_neg_out=not is_last))
                elif j > 0 and p == d - 1 and small_m:
                    new_r.append(lgate(0b0110, xv[p], ge, allow_neg_out=not is_last))
                else:
                    kb = (neg_w >> p) & 1
                    cp = carries[p]
                    delta = lgate(0b0100 if kb else 0b1000, ge, cp)
                    new_r.append(lgate(0b0110, xv[p], delta, allow_neg_out=not is_last))
            r_cur = new_r
            rmax = min(divisor - 1, xmax)
        r_cur = (r_cur + [ZERO_L] * d)[:d]
        return q_cur[:quotient_bits], r_cur

    if bound <= ODC_SWEEP_LIMIT and not has_lits and all(wi >= 0 for wi in wires) and len(set(wires)) == l:
        sub = rc.Circuit()
        sx = [sub.input() for _ in range(l)]
        sq_l, sr_l = _build_divider_body(sub, sx)
        sq_w = [wi if ng == 0 else sub.NOT(wi) for wi, ng in sq_l]
        sr_w = [wi if ng == 0 else sub.NOT(wi) for wi, ng in sr_l]
        cl, cl_out, _ = sweep_exact_valid(rc, sub, sq_w + sr_w, bound, l, negated_outputs_free=True)
        reach = set()
        stk = [wi for wi, _ in cl_out if wi >= 0]
        while stk:
            u = stk.pop()
            if u < 0 or u in reach:
                continue
            reach.add(u)
            nd = cl.nodes[u]
            if nd[0] == 'g':
                stk.extend((nd[2], nd[3]))
        pos_uses = set(wi for wi, ng in cl_out if ng == 0 and wi >= 0)
        for idx in reach:
            nd = cl.nodes[idx]
            if nd[0] == 'g':
                if nd[2] >= 0:
                    pos_uses.add(nd[2])
                if nd[3] >= 0:
                    pos_uses.add(nd[3])
        flip_root = {
            wi for wi, ng in cl_out
            if ng == 1 and wi >= 0 and cl.nodes[wi][0] == 'g' and wi not in pos_uses
        }
        mp = {rc.ZERO: rc.ZERO, rc.ONE: rc.ONE}
        in_i = 0
        for idx, nd in enumerate(cl.nodes):
            if nd[0] == 'in':
                mp[idx] = wires[in_i]
                in_i += 1
            elif idx not in reach:
                continue
            else:
                tbl = nd[1] ^ 15 if idx in flip_root else nd[1]
                mp[idx] = c.gate(tbl, mp[nd[2]], mp[nd[3]])
        final_w = [mp[wi] if (ng == 0 or wi in flip_root) else c.NOT(mp[wi]) for wi, ng in cl_out]
        return final_w[:quotient_bits], final_w[quotient_bits:]

    q_l, r_l = _build_divider_body(c, wires)
    return ([wi if ng == 0 else c.NOT(wi) for wi, ng in q_l],
            [wi if ng == 0 else c.NOT(wi) for wi, ng in r_l])


def digits_clean(rc, c, index, sizes, cap=None):
    cur = list(index)
    rem_cap = cap if cap is not None else prod(sizes)
    out = []
    for pos, size in enumerate(sizes):
        if pos + 1 == len(sizes):
            out.append(cur[:width(size)])
        else:
            next_cap = ceil_div(rem_cap, size)
            qb = width(next_cap)
            cur, dig = divide_clean(rc, c, cur, size, qb, cap=rem_cap)
            out.append(dig[:width(size)])
            rem_cap = next_cap
    return out


cache = lru_cache(None)


BLOCK = 32768


def ceil_div(value, divisor):
    return -(-value // divisor)


def width(count):
    return (count - 1).bit_length()


def inputs(circuit, count):
    return [circuit.input() for _ in range(count)]


def fixed(value, size):
    return [rc.ONE if bit else rc.ZERO for bit in rc.bits_of(value, size)]


def extend(bits, size):
    return (bits + [rc.ZERO] * size)[:size]


def logic_sum(circuit, bits, union=False):
    gate = circuit.OR if union else circuit.XOR
    result = rc.ZERO
    for bit in bits:
        result = gate(result, bit)
    return result


def ripple(circuit, left, right, subtract=False):
    carry = rc.ZERO
    result = []
    for first, second in zip(left, right):
        half = circuit.XOR(first, second)
        result.append(circuit.XOR(half, carry))
        table = 0b0010 if subtract else 0b1000
        carry = circuit.OR(circuit.gate(table, first, second), circuit.gate(table, half, carry))
    return result, carry


def digits(circuit, index, sizes, capacity=None):
    return cc.digits_clean(rc, circuit, index, sizes, cap=capacity)


def _load_shared_module(name):
    import importlib.util
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    for root in (here, os.path.join(here, 'files'), '/snapshot/files'):
        path = os.path.join(root, name + '.py')
        if os.path.isfile(path):
            spec = importlib.util.spec_from_file_location(name, path)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
    raise FileNotFoundError(name + '.py')


cdg = _load_shared_module('clean_digits')
cdg_decode = cdg.decode
cdg_decode_size = cdg.decode_size
cdg_decoder_top_dc = cdg.decoder_top_dc
cdg_digits = cdg.digits
cdg_digits_size = cdg.digits_size
cdg_effective_sizes = cdg.effective_sizes


def digit_query_gates(fields, modes, capacity=None):
    fields = tuple(fields)
    decoded = [mode in ('full', 'reduced') for mode in modes]
    gates = cdg_digits_size(rc, fields, capacity, decoded)
    effective = cdg_effective_sizes(fields, capacity if capacity else prod(fields))
    for pos, (length, mode) in enumerate(zip(fields, modes)):
        if mode is None:
            continue
        top_dc = (mode != 'full_exact' and pos + 1 < len(fields) and effective[pos] == length
                  and cdg_decoder_top_dc(length))
        gates += cdg_decode_size(length, mode == 'reduced', drop0=not top_dc)
    return gates


def point(family, variant, params, stated, size, servers, query, recon):
    return dict(family=family, variant=variant, params=params, source_stated=stated,
                n0=size, servers=servers, GQ=query, GR=recon, kc='perfect', kp='perfect')


def server(storage, reads, used, answer, setup, upload, download):
    return dict(S=storage, R=reads, B=reads, U=used, GA=answer, GP=setup, Cq=upload, Ca=download)


def classes(length, chunks):
    base, extra = divmod(length, chunks)
    assert base >= 1
    return [(base + 1, extra), (base, chunks - extra)] if extra else [(base, chunks)]


def nonsingle(bits):
    return (1 << bits) - 1 - bits


def generators(length, chunks):
    return sum(((1 << bits) - 1) * count for bits, count in classes(length, chunks))


def subsets(axes, degree):
    return tuple(combinations(axes, degree))


def axis_product(sizes, axes):
    return prod(sizes[axis] for axis in axes)


def inverse(sizes, axes):
    return tuple(axis for axis in range(len(sizes)) if axis not in axes)


def tensor_plan(sizes, mode, audit):
    axes = tuple(range(len(sizes)))
    order = len(axes) // 2
    assert len(axes) in (1, 3, 5, 7)
    live = (1, 2) if order == 2 else (order,)
    decode = tuple(group for degree in live for group in subsets(axes, degree))
    send = tuple(group for degree in range(order + 1) for group in subsets(axes, degree)) if audit else decode
    if mode in ('raw', 'cgks'):
        roots = (axes,)
    elif mode == 'sheet':
        roots = ((1, 2), (0, 2))
    elif mode == 'mix':
        roots = ((1, 2), (0,))
    else:
        roots = subsets(axes, order)
    parents = {}
    for group in send:
        current = group
        while current not in roots and current not in parents:
            target = next(root for root in roots if set(current) <= set(root))
            closed = next(axis for axis in target if axis not in current)
            larger = tuple(sorted(current + (closed,)))
            parents[current] = (larger, closed)
            current = larger
    return roots, parents, send, decode


def setup_rect(sizes, chunks, lanes, roots):
    expanded = [set(inverse(sizes, group)) for group in roots]
    extra = [generators(size, count) - size if count else 0 for size, count in zip(sizes, chunks)]
    return lanes * sum(axis_product(extra, axes) * axis_product(sizes, inverse(sizes, axes))
                       for degree in range(1, max(map(len, expanded)) + 1)
                       for axes in subsets(range(len(sizes)), degree) if any(set(axes) <= group for group in expanded))


@cache
def rectangle_address(first, second):
    circuit = rc.Circuit()
    left, right = inputs(circuit, first), inputs(circuit, second)
    result = ripple(circuit, right + left, extend(left, first + second), True)[0]
    return circuit.size(result)


def rect_tables(sizes, chunks, lanes, roots, layout, block, short=False):
    setup = setup_rect(sizes, chunks, lanes, roots)
    packing = cc.CleanLayout(block)
    storage = answer = reads = 0
    parts = [classes(size, count) if count else [] for size, count in zip(sizes, chunks)]
    if layout in ('compact', 'dd', 'scan'):
        for groups in parts:
            for bits, count in groups:
                assert bits >= 2
                answer += count * (2 * bits - 1 if layout == 'compact' else (2 << bits) - 4)
    for group in roots:
        length = lanes * axis_product(sizes, group)
        closed = inverse(sizes, group)
        lookups = axis_product(chunks, closed)
        answer += (lookups - 1) * length
        for shapes in product(*(enumerate(parts[axis]) for axis in closed)):
            bits = tuple(pair[1][0] for pair in shapes)
            tiles = prod(pair[1][1] for pair in shapes)
            if layout == 'stripes':
                specs = tuple(((axis, p_idx), cnt, b) for axis, (p_idx, (b, cnt)) in zip(closed, shapes))
                packing.add_tile_class(length, specs, tiles, min_weight=1)
                continue
            rows = prod((1 << size) - 1 for size in bits)
            storage += length * rows * tiles
            if layout == 'compact':
                assert length % block == 0 and len(closed) in (1, 2)
                reads += tiles * (length // block)
                answer += length * tiles
                if len(closed) == 2:
                    answer += tiles * (1 + rectangle_address(*sorted(bits)))
            else:
                assert len(closed) == 2
                answer += tiles * (rows + length * (2 * rows - 1))
    if layout == 'stripes':
        storage, reads, used, gates = packing.finish()
        if short and len(sizes) == 3:
            gates -= sum(packing.prefix_shared((axis, 0)) for axis in (1, 2) if chunks[axis])
        return storage, reads, used, answer + gates, setup
    if layout == 'compact':
        return storage, reads, block * reads, answer, setup
    if layout == 'dd':
        storage = setup + lanes * prod(sizes)
    return storage, ceil_div(storage, block), storage, answer, setup


def majority(size, side=None):
    target = size // 2 + 1
    if side is not None:
        target -= int((target - size - side) % 2 == 0)
        size -= 1
    return size - 1 + 2 * (target - 1) * (size - target)


def complement(sizes, lanes, block):
    degree = len(sizes)
    assert degree in (1, 3)
    axes = tuple(range(degree))
    stored = sum(axis_product(sizes, group) for count in range(1, degree + 1) for group in subsets(axes, count))
    if degree == 1:
        stored += 1
    setup = sum((sizes[axis] - 1) * (prod(sizes) // sizes[axis]) for axis in axes)
    gates = sum(majority(size) + size for size in sizes)
    if degree == 3:
        setup += sum(sizes[axis] * (sizes[(axis + 1) % degree] - 1) for axis in axes)
        gates += 3
        for axis in axes:
            first, second = inverse(sizes, (axis,))
            size = sizes[first] * sizes[second]
            gates += size
            gates += lanes * sizes[axis] * (2 * size + 2 * sizes[first] + 2 * sizes[second] + 3)
    else:
        gates += lanes * (2 * sizes[0] + 1)
    return stored * lanes, ceil_div(stored * lanes, block), stored * lanes, gates, setup * lanes


def projected(sizes, group, capacity):
    if not capacity or not sizes:
        return int(bool(capacity))
    layer = prod(sizes[:-1])
    if len(sizes) - 1 not in group:
        return projected(sizes[:-1], group, min(capacity, layer))
    full, rest = divmod(capacity, layer)
    return full * axis_product(sizes, group[:-1]) + projected(sizes[:-1], group[:-1], rest)


def rect_point(sizes, mode, chunks=(), lanes=1, layout='stripes', short=False, block=BLOCK, audit=False, prefix_size=None):
    sizes = tuple(sizes)
    chunks = tuple(chunks)
    order = len(sizes)
    assert min(sizes) >= (3 if short else 2) and lanes >= 1
    assert not short or (order in (1, 3) and all(count != 1 for count in chunks))
    roots, parents, send, decode = tensor_plan(sizes, mode, audit)
    size = prefix_size or lanes * prod(sizes)
    if prefix_size:
        assert lanes == 1 and mode == 'raw' and order == 3 and size < prod(sizes)
        assert all(projected(sizes, group, size) == axis_product(sizes, group) for group in send)
    modes = [None] + ['reduced' if (short and order == 1) else 'full'] * order
    query = digit_query_gates((lanes,) + sizes, modes, prefix_size) + sum(length - int(short) for length in sizes)
    upload = sum(sizes) - order * short
    download = sum(axis_product(sizes, group) for group in send)
    if mode == 'comp':
        storage, reads, used, gates, setup = complement(sizes, lanes, block)
    else:
        if mode in ('raw', 'cgks'):
            storage, reads, used, gates, setup = size, ceil_div(size, block), size, 0, 0
        else:
            storage, reads, used, gates, setup = rect_tables(sizes, chunks, lanes, roots, layout, block, short)
        if prefix_size:
            gates += sum(2 * projected(sizes, larger, size) - projected(sizes, group, size)
                         for group, (larger, _) in parents.items())
        else:
            gates += lanes * sum(axis_product(sizes, group) * (2 * sizes[closed] - 1)
                                 for group, (_, closed) in parents.items())
    if mode == 'cgks':
        assert not short and order == 3 and lanes == 1
        gates += 2 * sizes[0] - 1 + sum(sizes)
        download += 1
        decode += ((),)
    recon = 3 * (lanes - 1)
    for group in decode:
        length = axis_product(sizes, group)
        recon += lanes * (3 * length - 1 if len(group) == 1 else length + 3 * (length - 1))
    recon += lanes * (len(decode) - 1)
    if short:
        parity = sum(length - 2 for length in sizes)
        gates += parity
        if order == 3:
            download -= 2
            prefix = sum(2 * length - 4 for length in sizes[1:])
            gates += prefix + lanes * 2 * (sum(sizes[1:]) - 2)
            if layout != 'stripes':
                for length, count in zip(sizes[1:], chunks[1:]):
                    if not count:
                        continue
                    first = ceil_div(length, count)
                    gates -= first - 1 if layout == 'compact' else int(first == 2)
            recon += 2 * (parity + prefix + lanes * (2 * sizes[0] + sum(4 * length - 4 for length in sizes[1:])))
    if order == 1:
        family = 'cube-bim'
        variant = 'mat-' + mode
        stated = ((mode == 'raw' and lanes in (1, sizes[0]))
                  or (mode == 'tab' and lanes == 1 and not sizes[0] % chunks[0]))
    elif order == 3:
        family = 'cube-bim'
        variant = 'cube-' + mode
        stated = mode in ('cgks', 'raw') or (mode == 'tab' and len(set(chunks)) == 1 and not sizes[0] % chunks[0])
        stated = stated and lanes == 1 and len(set(sizes)) == 1
    else:
        family = 'tensor'
        variant = ('seven-masks' if order == 7 and not audit else 'tensor') + '-' + mode
        stated = (order == 7 and len(set(sizes)) == 1 and mode == 'tab' and len(set(chunks)) == 1
                  and sizes[0] % chunks[0] == 0 and chunks[0] & (chunks[0] - 1) == 0)
    if chunks:
        variant += '-' + layout
    if prefix_size:
        variant += '-prefix'
    if short:
        variant += '-short'
    if audit:
        variant = 'tensor-full'
        family = 'tensor'
        stated = mode == 'tab'
    stated = stated and not short and layout == 'stripes'
    params = dict(shape=list(sizes), k=lanes, chunks=list(chunks))
    record = server(storage, reads, used, gates, setup, upload, lanes * download)
    records = [record, dict(record)]
    if short and mode == 'comp':
        for side, current in enumerate(records):
            current['GA'] += sum(majority(length, side) - majority(length) for length in sizes)
    return point(family, variant, params, stated, size, records, query, recon)


def generator_offsets(circuit, mask, diagonal=False):
    valid = logic_sum(circuit, mask, True)
    offsets = [([circuit.gate(0b0100, valid, wire) for wire in mask], valid)]
    if diagonal:
        labels = [value for value in reversed(range(1 << len(mask))) if value.bit_count() >= 2]
        flags = []
        for label in labels:
            match = rc.ONE
            for pos, wire in enumerate(mask):
                match = circuit.gate(0b1000 if label >> pos & 1 else 0b0100, match, wire)
            flags.append(match)
        address = [logic_sum(circuit, (wire for rank, wire in enumerate(flags) if rank >> pos & 1), True)
                   for pos in range(width(len(labels)))]
        offsets.append((address, logic_sum(circuit, flags, True)))
    return offsets


@cache
def diagonal_offset_cost(bits):
    circuit = rc.Circuit()
    offsets = generator_offsets(circuit, inputs(circuit, bits), True)
    return circuit.size([wire for address, valid in offsets for wire in address + [valid]])





# ----------------------------------------------------------------------------- small-case test: rect family
# Pasted into costs.py after the scheme costs and before small_case_test.py (whose bit-sliced helpers _sl_*,
# _SctServer, _live_nodes, _absorbable_nots it uses); calls the builders (rc, cc, digits, rect_point, ...) directly.


# ----------------------------------------------------------------------------- shared builders, exhaustive
def _check_cdg_exhaustive(sizes, modes, cap=None):
    """The rect / radius query front end on EVERY index < cap: cdg_digits (fields with a decoder flagged) and
    cdg_decode per decoded field ('full' or 'reduced': indicator 0 not built), each in its own circuit as in the
    query. A plain field equals (x // prod(sizes[:j])) % sizes[j]; a decoded field's indicator v is 1 exactly when
    that digit is v. Built size == digit_query_gates(sizes, modes, cap)."""
    sizes = tuple(sizes)
    total = cap or prod(sizes)
    dig = rc.Circuit()
    idx = inputs(dig, width(total))
    fields = cdg_digits(rc, dig, idx, sizes, cap, [m is not None for m in modes])
    coords = [w for f in fields for w in f]
    q = rc.Circuit()
    q_fields = [inputs(q, len(f)) for f in fields]
    outs = []
    for f, qf, K, m in zip(fields, q_fields, sizes, modes):
        if m is None:
            outs.append(None)
        else:
            outs.append(cdg_decode(rc, q, qf, K, m == 'reduced', top_exact=f.top_exact))
    live_q = [w for o in outs if o for w in o if w is not None]
    built = dig.size(coords) + q.size(live_q)
    assert built == digit_query_gates(sizes, modes, cap), ('digit_query_gates', sizes, modes, cap, built)
    full = (1 << total) - 1
    dvals = _sl_eval(dig, {w: _sl_counter(b, total) for b, w in enumerate(idx)}, full)
    qvals = _sl_eval(q, {w: _sl_get(dvals, c, full) for w, c in zip(sum(q_fields, []), coords)}, full)
    rest = list(range(total))
    checked = 0
    for f, qf, K, m, o in zip(fields, q_fields, sizes, modes, outs):
        digit = [r % K for r in reversed(rest)]
        if m is None:
            for b, w in enumerate(f):
                want = int(''.join('1' if (v >> b) & 1 else '0' for v in digit), 2)
                assert _sl_get(dvals, w, full) == want, ('digit', sizes, cap, b)
        else:
            assert len(o) == K
            for v, w in enumerate(o):
                if w is None:
                    assert v == 0 and m == 'reduced'
                    continue
                want = int(''.join('1' if d == v else '0' for d in digit), 2)
                assert _sl_get(qvals, w, full) == want, ('indicator', sizes, modes, cap, v)
        checked += total
        rest = [r // K for r in rest]
    assert not any(rest), ('digits overflow', sizes, cap)
    return checked




def _check_generator_offsets(bits_list):
    """generator_offsets (plain: 2b - 1 gates; diagonal: diagonal_offset_cost) on every mask x < 2^b."""
    checked = 0
    for b in bits_list:
        for diagonal in (False, True):
            if diagonal and b < 3:
                continue
            c = rc.Circuit()
            mask = inputs(c, b)
            offs = generator_offsets(c, mask, diagonal)
            outs = [w for address, valid in offs for w in address + [valid]]
            if diagonal:
                assert c.size(outs) == diagonal_offset_cost(b)
            else:
                assert c.size(outs) == 2 * b - 1, ('offsets', b)
            labels = [v for v in reversed(range(1 << b)) if v.bit_count() >= 2]
            rank = {v: i for i, v in enumerate(labels)}
            for x in range(1 << b):
                got = c.evaluate(rc.bits_of(x, b), outs)
                a1, v1 = got[:b], got[b]
                assert v1 == int(x != 0)
                if x:
                    assert rc.from_bits(a1) == (1 << b) - 1 - x
                if diagonal:
                    a2, v2 = got[b + 1:-1], got[-1]
                    assert v2 == int(x.bit_count() >= 2)
                    if v2:
                        assert rc.from_bits(a2) == rank[x]
                checked += 1
    return checked


def _check_rectangle_address(pairs):
    """rectangle_address(f, s) on every valid offset pair (a < 2^f - 1, b < 2^s - 1): a (2^s - 1) + b."""
    checked = 0
    for f, s in pairs:
        c = rc.Circuit()
        left, right = inputs(c, f), inputs(c, s)
        res = ripple(c, right + left, extend(left, f + s), True)[0]
        assert c.size(res) == rectangle_address(f, s), ('rectangle_address', f, s)
        for a in range((1 << f) - 1):
            for b in range((1 << s) - 1):
                got = rc.from_bits(c.evaluate(rc.bits_of(a, f) + rc.bits_of(b, s), res))
                assert got == a * ((1 << s) - 1) + b, ('rect addr', f, s, a, b)
                checked += 1
    return checked


# ----------------------------------------------------------------------------- rect family: gate-level protocol


def _sct_positions(sizes):
    return [tuple(reversed(coords)) for coords in product(*(range(size) for size in reversed(sizes)))]


def _sct_split_chunks(size, count):
    if not count:
        return []
    start, result = 0, []
    for bits, number in classes(size, count):
        for _ in range(number):
            result.append(tuple(range(start, start + bits)))
            start += bits
    return result


def _sct_split(values, lengths):
    start, result = 0, []
    for length in lengths:
        result.append(values[start:start + length])
        start += length
    assert start == len(values)
    return result


def _sct_dot(circuit, left, right):
    return logic_sum(circuit, (circuit.AND(a, b) for a, b in zip(left, right)))


def _sct_choose(circuit, values, selector):
    return rc.build_mux_tree(circuit, [[w] for w in values], selector)[0]


def _sct_expand(circuit, tail, side):
    """Short coding: restore mask bit 0 so the full mask has weight parity K + side (K - 2 gates)."""
    first = logic_sum(circuit, tail[:-1])
    gate = circuit.XNOR if (len(tail) + 1 + side) % 2 else circuit.XOR
    return [gate(first, tail[-1])] + tail


def _sct_prefix(circuit, mask, side, chain='or'):
    """First-set-position flags of the full mask over positions 1 .. K-1, as signed literals (wire, negated):
    flag p = [m_p = 1 and m_0 .. m_{p-1} = 0] for p < K - 1, and the last flag / `empty` is [m_0 .. m_{K-2} = 0].
    NOT-free, 2K - 4 gates. chain 'or' keeps a_p = m_0 OR .. OR m_p (shared with the compact layout's
    generator_offsets OR chain); chain 'nor' keeps z_p = NOT a_p = z_{p-1} AND NOT m_p, which are the index-0 flags
    of the chunk-0 full decoder, while the flags m_p AND z_{p-1} are its index-2^p flags (stripes layout, R4)."""
    flags = []
    if chain == 'or':
        active = (mask[0], 1)                        # literal NOT a_0
        for wire in mask[1:-1]:
            flags.append((circuit.gate(0b0100, wire, active[0]), 0))
            active = (circuit.OR(wire, active[0]), 1)
    else:
        active = (mask[0], 1)
        for wire in mask[1:-1]:
            if active[1]:                            # z_0 = NOT m_0 as a literal
                flags.append((circuit.gate(0b0100, wire, active[0]), 0))
                active = (circuit.gate(0b0001, wire, active[0]), 0)
            else:
                flags.append((circuit.AND(active[0], wire), 0))
                active = (circuit.gate(0b0100, active[0], wire), 0)   # z AND NOT m
    if (len(mask) + side) % 2:
        return flags + [active], (rc.ZERO, 0)
    return flags + [(rc.ZERO, 0)], active


def _sct_and(circuit, lit, wire):
    """lit AND wire for a signed literal (absorbs the negation into the gate table)."""
    w, neg = lit
    return circuit.gate(0b0010, w, wire) if neg else circuit.AND(w, wire)


def _sct_and_not(circuit, wire, lit):
    """wire AND NOT lit."""
    w, neg = lit
    return circuit.AND(wire, w) if neg else circuit.gate(0b0100, wire, w)


def _sct_encode(circuit, vectors, masks, side, chain='or'):
    head = list(vectors[0])
    tails = []
    for axis in (1, 2):
        flags, empty = _sct_prefix(circuit, masks[axis], side, chain)
        vector = vectors[axis]
        tails.extend(circuit.XOR(w, _sct_and(circuit, f, vector[0])) for w, f in zip(vector[1:], flags))
        head[axis - 1] = circuit.XOR(head[axis - 1], _sct_and(circuit, empty, vector[0]))
    return head + tails


def _sct_decode_short(circuit, answer, masks, side):
    vectors = _sct_split(answer, [len(mask) - int(axis > 0) for axis, mask in enumerate(masks)])
    flags, empty = zip(*(_sct_prefix(circuit, mask, side) for mask in masks[1:]))
    for axis in range(2):
        vectors[0][axis] = _sct_and_not(circuit, vectors[0][axis], empty[axis])
    common = _sct_dot(circuit, vectors[0], masks[0])
    head, *tails = _sct_split(answer, [len(v) for v in vectors])
    for index, tail in enumerate(tails):
        value = circuit.XOR(common, _sct_dot(circuit, masks[index + 1][1:], tail))
        first = circuit.XOR(value, _sct_and(circuit, empty[index], head[index]))
        vectors[index + 1] = [first] + [circuit.XOR(w, _sct_and(circuit, f, first)) for w, f in zip(tail, flags[index])]
    return sum(vectors, [])


def _sct_rect_tables(server, prep, parity, sizes, lanes, chunks, masks, roots, layout):
    """Answer-side table lookups of `rect_tables`: for each root (open set), one row per chunk combination of
    the closed axes, selected by the chunk masks (CleanLayout stripes, or compact offsets + rectangle_address),
    XOR-accumulated. Rows hold memoized Cartesian parities built in `prep`."""
    circuit = server.circuit
    partitions = [_sct_split_chunks(size, count) for size, count in zip(sizes, chunks)]
    offsets = {}
    if layout == 'compact':
        for axis, parts in enumerate(partitions):
            for chunk in parts:
                offsets[axis, chunk] = generator_offsets(circuit, [masks[axis][p] for p in chunk])[0]
    tables = {}
    for group in roots:
        closed = inverse(sizes, group)
        coords = _sct_positions((lanes,) + tuple(sizes[axis] for axis in group))
        acc = [rc.ZERO] * len(coords)
        for batch in product(*(partitions[axis] for axis in closed)):
            indexes = list(zip(closed, batch))
            if layout == 'compact':
                indexes.sort(key=lambda pair: len(pair[1]))
            limits = [1 << len(chunk) for _, chunk in indexes]
            labels = _sct_positions(limits) if layout == 'stripes' else list(
                product(*(range(1, limit) for limit in limits)))
            rows = []
            for label in labels:
                values = {axis: tuple(v for i, v in enumerate(chunk) if key >> i & 1)
                          for (axis, chunk), key in zip(indexes, label)}
                row = []
                for lane, *index in coords:
                    values.update({axis: (coord,) for axis, coord in zip(group, index)})
                    row.append(parity(lane, tuple(values[axis] for axis in range(len(sizes)))))
                rows.append(row)
            if layout == 'stripes':
                answer = server.striped(rows, [[masks[axis][p] for p in chunk] for axis, chunk in indexes])
            else:
                answer = server.compact(list(reversed(rows)), [offsets[key] for key in indexes])
            acc = [circuit.XOR(total, more) for total, more in zip(acc, answer)]
        tables[group] = dict(zip(coords, acc))
    return tables


def _sct_rect_parity(prep, database, sizes, lanes):
    by_index = dict(zip(_sct_positions((lanes,) + tuple(sizes)), database))
    memo = {}

    def parity(lane, groups):
        key = (lane, groups)
        if key in memo:
            return memo[key]
        if not all(groups):
            result = rc.ZERO
        else:
            result = None
            for axis, values in enumerate(groups):
                if len(values) > 1:
                    left = groups[:axis] + (values[:1],) + groups[axis + 1:]
                    right = groups[:axis] + (values[1:],) + groups[axis + 1:]
                    result = prep.XOR(parity(lane, left), parity(lane, right))
                    break
            if result is None:
                result = by_index[(lane,) + tuple(values[0] for values in groups)]
        memo[key] = result
        return result
    return parity


def _sct_affine_in(circuit, tainted, addresses=()):
    """Mechanical check that every output is an affine (GF(2)) function of the `tainted` wires (database bits)
    for each fixed value of the other inputs: no gate combines two tainted wires except XOR / XNOR, and no read
    address depends on a tainted wire. Returns the tainted-node set."""
    taint = set(tainted)
    for idx, node in enumerate(circuit.nodes):
        if node[0] == 'not' and node[1] in taint:
            taint.add(idx)
        elif node[0] == 'g':
            a, b = node[2] in taint, node[3] in taint
            if a and b:
                assert node[1] in (6, 9), ('non-affine gate on database wires', idx, node)
            if a or b:
                taint.add(idx)
    assert not taint & set(addresses), 'read address depends on stored data'
    return taint


def rect_protocol_check(sizes, mode, chunks, lanes=1, layout='stripes', short=False, block=8, seeds=(1, 2),
                        basis=False, capture=None):
    """Build the whole rect protocol at gate level (query, both answer circuits with reads, preprocessing,
    reconstruction) for rect_point(sizes, mode, chunks, lanes, layout, short, block); check every cost of the
    point against the built circuits, then run it on EVERY index and EVERY coin assignment for each random
    database in `seeds` (and the all-zero database), checking the output bit and the privacy of both queries.
    Returns (checked_count, mismatches) where mismatches lists (quantity, claimed, built)."""
    sizes = tuple(sizes)
    chunks = tuple(chunks)
    d = len(sizes)
    point = rect_point(sizes, mode, chunks, lanes, layout, short, block)
    n0 = point['n0']
    roots, parents, send, decode = tensor_plan(sizes, mode, False)
    mism = []

    # ---- client query: digits and one-hot decoders (cdg_digits + cdg_decode), mask flips
    dig_c = rc.Circuit()
    index = inputs(dig_c, width(n0))
    fields = cdg_digits(rc, dig_c, index, (lanes,) + sizes, None, [False] + [True] * d)
    coords = sum(fields, [])
    q_c = rc.Circuit()
    q_fields = [inputs(q_c, len(f)) for f in fields]
    lane_index, axis_digits = q_fields[0], q_fields[1:]
    # one-hot of each coordinate (indicator 0 is neither sent nor used in the short matrix: 'reduced')
    units = [cdg_decode(rc, q_c, dg, size, short and d == 1, top_exact=f.top_exact)
             for dg, size, f in zip(axis_digits, sizes, fields[1:])]
    coins = [inputs(q_c, size - int(short)) for size in sizes]
    flipped = [[q_c.XOR(c, u) for c, u in zip(cs, unit[int(short):])] for cs, unit in zip(coins, units)]
    queries = [sum(coins, []), sum(flipped, [])]
    state = list(lane_index) + (sum(units, []) if d > 1 else [])
    compressed = short and d == 3
    if compressed:
        state += queries[0] + queries[1]
    built_gq = dig_c.size(coords) + q_c.size(queries[1] + state)
    if built_gq != point['GQ']:
        mism.append(('GQ', point['GQ'], built_gq))
    q_nots = _absorbable_nots(q_c, queries[1] + state)

    # ---- preprocessing + servers
    prep = rc.Circuit()
    database = inputs(prep, n0)
    parity = _sct_rect_parity(prep, database, sizes, lanes)
    lengths = [size - int(short) for size in sizes]
    servers = []
    for side in (0, 1):
        record = point['servers'][side]
        server = _SctServer(record['Cq'], block)
        circuit = server.circuit
        masks = _sct_split(server.query, lengths)
        if short:
            masks = [_sct_expand(circuit, tail, side) for tail in masks]
        tables = _sct_rect_tables(server, prep, parity, sizes, lanes, chunks, masks, roots, layout)
        for group in sorted(parents, key=len, reverse=True):
            parent, closed = parents[group]
            pos_in = parent.index(closed) + 1
            tables[group] = {}
            for cd in _sct_positions((lanes,) + tuple(sizes[axis] for axis in group)):
                data = [tables[parent][cd[:pos_in] + (p,) + cd[pos_in:]] for p in range(sizes[closed])]
                tables[group][cd] = _sct_dot(circuit, data, masks[closed])
        answer = [w for lane in range(lanes) for group in send for cd, w in tables[group].items() if cd[0] == lane]
        if compressed:
            answer = sum((_sct_encode(circuit, _sct_split(vec, sizes), masks, side,
                                      'nor' if layout == 'stripes' else 'or')
                          for vec in _sct_split(answer, [sum(sizes)] * lanes)), [])
        storage = server.finish(answer)
        built = dict(S=len(storage), R=len(server.nodes), B=len(server.nodes),
                     U=sum(len(w) for _, _, w in server.nodes),
                     GA=circuit.size(answer + server.addresses), GP=prep.size(storage),
                     Cq=len(server.query), Ca=len(answer))
        for key, value in built.items():
            if record[key] != value:
                mism.append((key + str(side), record[key], value))
        live = _live_nodes(circuit, answer + server.addresses)
        assert set(circuit.inputs) <= live, ('dead input or read wire', sizes, side)
        server.nots = _absorbable_nots(circuit, answer + server.addresses)
        servers.append(server)

    # ---- reconstruction
    recon = rc.Circuit()
    received = [inputs(recon, len(s.answers)) for s in servers]
    st = inputs(recon, len(state))
    r_lane = st[:len(lane_index)]
    rest = st[len(lane_index):]
    r_units = None
    if d == 3:
        r_units = _sct_split(rest[:sum(sizes)], sizes)
        rest = rest[sum(sizes):]
    recovered = []
    for side, answer in enumerate(received):
        words = _sct_split(answer, [len(answer) // lanes] * lanes)
        if compressed:
            masks = _sct_split(rest[side * sum(lengths):(side + 1) * sum(lengths)], lengths)
            masks = [_sct_expand(recon, tail, side) for tail in masks]
            words = [_sct_decode_short(recon, word, masks, side) for word in words]
        recovered.append([dict(zip(send, _sct_split(word, [axis_product(sizes, g) for g in send])))
                          for word in words])
    results = []
    for first, second in zip(*recovered):
        terms = []
        for group in decode:
            values = [recon.XOR(a, b) for a, b in zip(first[group], second[group])]
            if len(group) == 1:
                terms.append(_sct_dot(recon, values, r_units[group[0]]))
            else:
                assert not group
                terms.append(values[0])
        results.append(logic_sum(recon, terms))
    result = _sct_choose(recon, results, r_lane)
    built_gr = recon.size([result])
    if built_gr != point['GR']:
        mism.append(('GR', point['GR'], built_gr))
    assert set(sum(received, [])) <= _live_nodes(recon, [result])
    r_nots = _absorbable_nots(recon, [result])

    # ---- exhaustive execution: every index x < n0 and every coin assignment
    c_bits = sum(lengths)
    per = 1 << c_bits
    count = n0 * per
    full = (1 << count) - 1
    blockmask = (1 << per) - 1
    idx_cols = {w: _sl_counter(c_bits + b, count) for b, w in enumerate(index)}
    dvals = _sl_eval(dig_c, idx_cols, full)
    coin_cols = [_sl_counter(j, count) for j in range(c_bits)]
    qcols = {w: _sl_get(dvals, c, full) for w, c in zip(sum(q_fields, []), coords)}
    qcols.update(zip(sum(coins, []), coin_cols))
    qvals = _sl_eval(q_c, qcols, full)
    query_cols = [[_sl_get(qvals, w, full) for w in q] for q in queries]
    state_cols = [_sl_get(qvals, w, full) for w in state]
    # privacy: server 0 receives the coins; server 1 receives coins XOR f(x): a bijection of the coins for each x
    for side in (0, 1):
        for p, col in enumerate(query_cols[side]):
            diff = col ^ coin_cols[p]
            if side == 0:
                assert diff == 0, ('privacy0', sizes, p)
            for x in range(n0):
                blk = (diff >> (x * per)) & blockmask
                assert blk in (0, blockmask), ('privacy1', sizes, p, x)
    # every output is affine in the database for fixed (index, coins): prep, answers, reconstruction
    _sct_affine_in(prep, database)
    for server in servers:
        _sct_affine_in(server.circuit, [w for _, _, ws in server.nodes for w in ws], server.addresses)
    _sct_affine_in(recon, received[0] + received[1])
    checked = 0
    import random as _random
    databases = [[0] * n0]
    for seed in seeds:
        rng = _random.Random(seed)
        databases.append([rng.getrandbits(1) for _ in range(n0)])
    if basis:
        # affine + correct on 0 and on every unit vector => correct on every database
        databases += [[int(j == k) for k in range(n0)] for j in range(n0)]
    for data in databases:
        answers = []
        for side, server in enumerate(servers):
            storage_bits = prep.evaluate(data, server.storage)
            answers.append(server.run(query_cols[side], storage_bits, full))
        rcols = dict(zip(received[0] + received[1] + st, answers[0] + answers[1] + state_cols))
        rvals = _sl_eval(recon, rcols, full)
        if capture is not None and capture.get('inputs_runs') is not None:
            capture['inputs_runs'].append(
                [[sv.last_vals[w] for w in sv.circuit.inputs] for sv in servers]
                + [[_sl_get(rvals, w, full) for w in recon.inputs]])
        if capture is not None:
            # per-wire running fingerprints of the columns (and of their complements) over all database runs
            import hashlib as _hashlib
            nbytes = (count + 7) // 8
            for key, vals in [('s0', servers[0].last_vals), ('s1', servers[1].last_vals), ('r', rvals)]:
                acc = capture.setdefault(key, None)
                if acc is None:
                    acc = capture[key] = [[_hashlib.blake2b(digest_size=16), _hashlib.blake2b(digest_size=16),
                                           True, True] for _ in vals]
                for i, v in enumerate(vals):
                    a = acc[i]
                    a[0].update(v.to_bytes(nbytes, 'little'))
                    a[1].update((full ^ v).to_bytes(nbytes, 'little'))
                    a[2] = a[2] and v == 0
                    a[3] = a[3] and v == full
        got = _sl_get(rvals, result, full)
        want = 0
        for x in range(n0 - 1, -1, -1):
            want = (want << per) | (blockmask if data[x] else 0)
        assert got == want, ('rect output', sizes, mode, chunks, lanes, layout, short, block, data)
        checked += count
    if capture is not None:
        capture.update(dig=(dig_c, coords, dvals), query=(q_c, queries[1] + state, qvals, q_fields, coins),
                       servers=[(sv.circuit, sv.answers + sv.addresses) for sv in servers],
                       recon=(recon, [result]), full=full, n0=n0, per=per, index=index)
    return checked, mism, dict(q_nots=len(q_nots), a_nots=[len(s.nots) for s in servers], r_nots=len(r_nots))


def rect_coverage_targets():
    """Builders and cost functions whose listed-point arcs the rect small cases cover."""
    return ['rect_point', 'rect_tables', 'tensor_plan', 'setup_rect', 'CleanLayout', 'clean_striped_select',
            'digits_clean', 'divide_clean', 'sweep_exact_valid', 'prune_odc_valid', 'decode_clean',
            'generator_offsets', 'rectangle_address', 'ripple', 'onehot_query_gates']


# ----------------------------------------------------------------------------- rect family: cases and test
# Rect family whole-protocol cases: (sizes, mode, chunks, lanes, layout, short, block, basis). Each is built at gate
# level (query, both answer circuits with reads, preprocessing, reconstruction); every cost of rect_point is compared
# with the built circuits; the protocol runs on EVERY index and EVERY coin assignment for the zero database, two
# random databases and, when `basis`, every unit database (with the mechanical affinity check this covers EVERY
# database); privacy is checked for both servers on every index.
SCT_RECT_CASES = (
    ((4, 4, 4), 'tab', (2, 2, 2), 1, 'stripes', False, 4, False),    # non-short tab, full stripes (cube-tab-stripes)
    ((3, 3, 3), 'tab', (2, 2, 2), 2, 'stripes', True, 8, True),      # short tab, lanes, dynamic + static pool
    ((3, 4, 5), 'mix', (2, 2, 2), 1, 'stripes', True, 8, True),      # mix roots ((1,2),(0,)), shared prefix flag x2
    ((3, 4, 4), 'sheet', (2, 2, 0), 1, 'stripes', True, 8, True),    # sheet, no shared flag
    ((3, 6, 3), 'sheet', (2, 2, 0), 1, 'stripes', True, 8, True),    # sheet, shared prefix flag (static width 3)
    ((5, 4, 4), 'tab', (2, 2, 2), 1, 'compact', True, 1, False),     # compact offsets + rectangle_address
    ((5,), 'tab', (2,), 2, 'stripes', True, 8, True),                # matrix short (order 1), r = 1
    ((10,), 'tab', (3,), 2, 'stripes', True, 8, True),               # matrix short, first_dead bypass (2 <= r <= h/2)
    ((3, 6, 6), 'tab', (2, 2, 2), 1, 'stripes', True, 16, False),    # repeated multi-chunk dynamic stripes
    ((3, 3, 3), 'tab', (2, 2, 2), 8, 'stripes', True, 8, False),     # full-stripe-only tiles (no chunk decoders)
    ((3, 8, 3), 'sheet', (2, 2, 0), 1, 'stripes', True, 8, False),   # R4: prefix chain = 3-bit dynamic decoder
)


# Query front end (cdg_digits + cdg_decode) on every index below the capacity: (sizes, modes, capacity or None)
SCT_DIGIT_CASES = (
    ((1, 3, 3, 3), (None, 'full', 'full', 'full'), None),
    ((2, 5, 5, 5), (None, 'full', 'full', 'full'), None),
    ((4, 7, 9), (None, 'full', 'full'), None),
    ((3, 5, 7), (None, 'full', 'full'), 89),
    ((1, 37, 37, 37), (None, 'full', 'full', 'full'), None),
    ((3, 17, 17, 17), (None, 'full', 'full', 'full'), None),
    ((2, 10), (None, 'reduced'), None),
    ((4, 11), (None, 'reduced'), None),
    ((8, 21), (None, 'reduced'), None),
    ((3, 9), (None, 'reduced'), None),
    ((5, 9), (None, 'reduced'), None),      # pruned divider step substituted by an input literal
)


SCT_OFFSET_BITS = (2, 3, 4, 5)


SCT_RECT_ADDRESS_PAIRS = ((1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4))


def test_rect():
    """Small-case test of the rect family: cdg_digits + cdg_decode (every index), generator_offsets and rectangle_address
    (every valid input), and the whole protocol of every case in SCT_RECT_CASES. Returns the number of checks."""
    checked = 0
    for sizes, modes, cap in SCT_DIGIT_CASES:
        checked += _check_cdg_exhaustive(sizes, modes, cap)
    checked += _check_generator_offsets(SCT_OFFSET_BITS)
    checked += _check_rectangle_address(SCT_RECT_ADDRESS_PAIRS)
    for sizes, mode, chunks, lanes, layout, short, block, basis in SCT_RECT_CASES:
        count, mismatches, nots = rect_protocol_check(sizes, mode, chunks, lanes, layout, short, block, basis=basis)
        assert not mismatches, ('rect cost mismatch', sizes, mode, chunks, lanes, layout, short, block, mismatches)
        assert nots == dict(q_nots=0, a_nots=[0, 0], r_nots=0), ('absorbable NOT', sizes, mode, nots)
        checked += count
    return checked
# ============================================================================ small-case test (rules §8 item 5)
# Order in costs.py: sections 1-3 (builders and cost theorems), then the family test files of this package
# (rect.py / sym3.py / radius.py, any subset), then this file. Families are selected by SCT_FAMILIES; a family's
# test file must be present when the family is selected, and absent families are never referenced at run time.
# Stdin entrypoint, "small_case_test" mode (request field "part", default "all"):
#     elif mode == "small_case_test":
#         print(_json.dumps(sct_entrypoint_small_case_test(req)))
# part "all" runs every selected test untraced; part "coverage" runs the same tests under the line-arc tracer and
# asserts that every arc fired by this package's listed points (_SCT_LISTED_ARCS) is fired by the tests.

SCT_FAMILIES = ('rect',)

# Shared-builder tests each family's counted circuits need (their own test files test the rest).
#   decode: cc.decode_clean on every digit value (rect query one-hots, sym3 membership decoders, radius column
#           one-hots); layout: CleanLayout against clean_striped_select on every mask (rect and sym3 tables).
SCT_SHARED_BY_FAMILY = {'rect': ('decode', 'layout'), 'sym3': ('decode', 'layout'), 'radius': ('decode',)}
SCT_FAMILY_TESTS = {'rect': 'test_rect', 'sym3': 'test_sym3', 'radius': 'test_radius'}


# ----------------------------------------------------------------------------- bit-sliced evaluation and shared helpers
def _sl_counter(bit, count):
    """Bit-sliced column of bit `bit` of the sample counter s over samples s = 0 .. count - 1."""
    half = 1 << bit
    period = half << 1
    pattern = ((1 << half) - 1) << half
    length = period
    while length < count:
        pattern |= pattern << length
        length <<= 1
    return pattern & ((1 << count) - 1)


def _sl_eval(circuit, columns, full, reads=None):
    """Evaluate every node of `circuit` bit-sliced. `columns` maps input wire -> column. `reads`, if given, is
    a callable(input_wire, vals) giving the column of an input wire that is a read-node output (evaluated
    lazily, after the read's address wires, which always precede it)."""
    vals = [0] * len(circuit.nodes)
    for idx, node in enumerate(circuit.nodes):
        kind = node[0]
        if kind == 'in':
            col = columns.get(idx)
            if col is None:
                col = reads(idx, vals) if reads is not None else 0
            vals[idx] = col
        elif kind == 'not':
            a = node[1]
            vals[idx] = full ^ (0 if a == rc.ZERO else full if a == rc.ONE else vals[a])
        else:
            t, a, b = node[1], node[2], node[3]
            va = 0 if a == rc.ZERO else full if a == rc.ONE else vals[a]
            vb = 0 if b == rc.ZERO else full if b == rc.ONE else vals[b]
            if t == 6:
                r = va ^ vb
            elif t == 8:
                r = va & vb
            elif t == 14:
                r = va | vb
            elif t == 9:
                r = full ^ va ^ vb
            elif t == 4:
                r = va & (full ^ vb)
            elif t == 2:
                r = (full ^ va) & vb
            elif t == 1:
                r = full ^ (va | vb)
            else:
                r = 0
                if t & 1:
                    r |= (full ^ va) & (full ^ vb)
                if t & 2:
                    r |= (full ^ va) & vb
                if t & 4:
                    r |= va & (full ^ vb)
                if t & 8:
                    r |= va & vb
            vals[idx] = r
    return vals


def _sl_get(vals, wire, full):
    return 0 if wire == rc.ZERO else full if wire == rc.ONE else vals[wire]


def _sl_lit(vals, lit, full):
    wire, neg = lit
    return _sl_get(vals, wire, full) ^ (full if neg else 0)


def _sl_value(vals, wires, sample, full):
    return sum(((_sl_get(vals, w, full) >> sample) & 1) << p for p, w in enumerate(wires))


def _live_nodes(circuit, outputs):
    seen, stack = set(), [o for o in outputs if o >= 0]
    while stack:
        v = stack.pop()
        if v in seen:
            continue
        seen.add(v)
        node = circuit.nodes[v]
        if node[0] == 'g':
            stack.extend(u for u in node[2:] if u >= 0)
        elif node[0] == 'not' and node[1] >= 0:
            stack.append(node[1])
    return seen


def _absorbable_nots(circuit, outputs):
    """Live standalone NOT gates that feed only 2-input gates (rules §5 kind 3: negation absorbable)."""
    live = _live_nodes(circuit, outputs)
    outs = set(outputs)
    users = {}
    for v in live:
        node = circuit.nodes[v]
        if node[0] == 'g':
            for u in node[2:]:
                users.setdefault(u, []).append(v)
    return sorted(v for v in live if circuit.nodes[v][0] == 'not' and v not in outs and users.get(v))


def _check_decoders_exhaustive(lengths):
    """cc.decode_clean on every digit value < q: output v is 1 exactly for digit v; live size ==
    decode_clean_size(q); NOT-free for q != 2 (q = 2 returns NOT(d0) as its leaf 0, an output)."""
    checked = 0
    for q in lengths:
        wq = width(q)
        c = rc.Circuit()
        dig = inputs(c, max(1, wq))
        outs = cc.decode_clean(rc, c, dig[:wq], q)
        assert len(outs) == q
        assert c.size(outs) == cc.decode_clean_size(q), ('decode_clean_size', q, c.size(outs))
        assert q == 2 or not any(c.nodes[u][0] == 'not' for u in _live_nodes(c, outs)), ('decode NOT', q)
        full = (1 << q) - 1
        vals = _sl_eval(c, {w: _sl_counter(b, q) for b, w in enumerate(dig)}, full)
        for v, o in enumerate(outs):
            assert _sl_get(vals, o, full) == 1 << v, ('decode_clean', q, v)
        checked += q * q
    return checked


class _SctServer:
    """One server's answer circuit: query inputs, read nodes (address wires + constant base), static scans."""

    def __init__(self, upload, block):
        self.block = block
        self.circuit = rc.Circuit()
        self.query = inputs(self.circuit, upload)
        self.dynamic, self.static, self.fixed, self.nodes = [], [], [], []

    def read(self, address, base):
        wires = inputs(self.circuit, self.block)
        self.nodes.append((list(address), base, wires))
        return wires

    def scan(self, data):
        wires = inputs(self.circuit, len(data))
        self.static.extend(data)
        self.fixed.extend(wires)
        return wires

    def striped(self, rows, mask_chunks, min_weight=1, **options):
        def read_fn(address, data):
            base = len(self.dynamic) // self.block
            assert len(data) % self.block == 0
            self.dynamic.extend(data)
            return self.read(address, base)
        return cc.clean_striped_select(rc, self.circuit, rows, mask_chunks, self.block, read_fn, self.scan,
                                       min_weight=min_weight, **options)

    def compact(self, rows, offsets):
        circuit = self.circuit
        address, valid = offsets[0]
        if len(offsets) == 2:
            second, other = offsets[1]
            valid = circuit.AND(valid, other)
            address = ripple(circuit, second + address, address + [rc.ZERO] * len(second), True)[0]
        output = []
        for column in range(0, len(rows[0]), self.block):
            data = self.read(address, len(self.dynamic) // self.block)
            self.dynamic.extend(wire for row in rows for wire in row[column:column + self.block])
            output.extend(circuit.AND(valid, wire) for wire in data)
        return output

    def finish(self, answers):
        for start in range(0, len(self.static), self.block):
            self.nodes.append(([], (len(self.dynamic) + start) // self.block, self.fixed[start:start + self.block]))
        self.answers = answers
        self.addresses = [w for address, _, _ in self.nodes for w in address]
        self.storage = self.dynamic + self.static
        return self.storage

    def run(self, query_cols, storage_bits, full):
        """Sliced execution on all samples; checks every address is in range and no block is read twice in one
        execution (so B = R); returns the answer columns."""
        where = {}
        for r, (_, _, wires) in enumerate(self.nodes):
            for pos, w in enumerate(wires):
                where[w] = (r, pos)
        done = {}
        seen_blocks = {}
        block = self.block
        size = len(storage_bits)

        def reads(idx, vals):
            r, pos = where[idx]
            if r not in done:
                address, base, wires = self.nodes[r]
                acols = [_sl_get(vals, w, full) for w in address]
                cols = [0] * len(wires)
                for a in range(1 << len(acols)):
                    sel = full
                    for b, col in enumerate(acols):
                        sel &= col if (a >> b) & 1 else full ^ col
                        if not sel:
                            break
                    if not sel:
                        continue
                    blk = base + a
                    assert 0 <= blk * block < size, ('read address out of range', blk)
                    assert not (seen_blocks.get(blk, 0) & sel), ('block read twice', blk)
                    seen_blocks[blk] = seen_blocks.get(blk, 0) | sel
                    for p in range(len(wires)):
                        if storage_bits[blk * block + p]:
                            cols[p] |= sel
                done[r] = cols
            return done[r][pos]
        columns = dict(zip(self.query, query_cols))
        vals = _sl_eval(self.circuit, columns, full, reads)
        self.last_vals = vals
        return [_sl_get(vals, w, full) for w in self.answers]


def _check_clean_layout(cases):
    """CleanLayout (costs) against clean_striped_select (circuit) for one tile class per case
    (block, length, chunk widths, min_weight): S, R, U and GA equal, and for EVERY mask assignment the selected
    row equals the stored row of that mask (rows with a chunk of weight < min_weight are zero, others random)."""
    import random as _random
    rng = _random.Random(7)
    checked = 0
    for block, length, widths, min_weight in cases:
        layout = cc.CleanLayout(block)
        layout.add_tile_class(length, tuple((('t', i), 1, b) for i, b in enumerate(widths)), 1,
                              min_weight=min_weight)
        expect = layout.finish()
        total = sum(widths)
        rows_bits = []
        for label in range(1 << total):
            live, off = True, 0
            for b in widths:
                if ((label >> off) & ((1 << b) - 1)).bit_count() < min_weight:
                    live = False
                off += b
            rows_bits.append([rng.getrandbits(1) if live else 0 for _ in range(length)])
        server = _SctServer(0, block)
        circuit = server.circuit
        chunks = [inputs(circuit, b) for b in widths]
        rows = [[rc.ONE if bit else rc.ZERO for bit in row] for row in rows_bits]
        out = server.striped(rows, chunks, min_weight)
        storage = server.finish(out)
        got = (len(storage), len(server.nodes), sum(len(w) for _, _, w in server.nodes),
               circuit.size(out + server.addresses))
        assert got == expect, ('CleanLayout', block, length, widths, min_weight, got, expect)
        assert not _absorbable_nots(circuit, out + server.addresses)
        count = 1 << total
        full = (1 << count) - 1
        cols = [_sl_counter(j, count) for j in range(total)]
        storage_bits = [1 if w == rc.ONE else 0 for w in storage]
        res = server.run([], storage_bits, full) if False else None
        # masks are inputs of the circuit (not query wires of the server object): run with them as columns
        server.query = sum(chunks, [])
        res = server.run(cols, storage_bits, full)
        for col, column in enumerate(res):
            want = int(''.join(str(rows_bits[label][col]) for label in range(count - 1, -1, -1)), 2)
            assert column == want, ('CleanLayout select', block, length, widths, min_weight, col)
        checked += count * length
    return checked


SCT_DECODER_COUNTS = tuple(range(1, 70))

# CleanLayout tile classes checked in isolation on every mask: (block, length, chunk widths, min_weight). Covers the
# full-stripe read, dynamic split-low (one chunk / several chunks, mux and decoder selection), the zero-free static
# pool (one chunk / chunk products) and the min_weight = 2 diagonal tiles (static and dynamic).
SCT_LAYOUT_CASES = (
    (8, 11, (3,), 1),
    (8, 7, (2, 2), 1),
    (16, 7, (3, 2), 1),
    (8, 3, (2, 2, 1), 1),
    (8, 9, (3,), 2),
    (8, 5, (4,), 2),
    (16, 3, (4,), 2),
)


def _sct_clear_caches():
    for value in list(globals().values()):
        if callable(getattr(value, 'cache_clear', None)):
            value.cache_clear()
    globals().get('_FINALIZED_UNRANK_CACHE', {}).clear()


def _sct_shared_tests(families):
    needed = {name for family in families for name in SCT_SHARED_BY_FAMILY[family]}
    checked = 0
    if 'decode' in needed:
        checked += _check_decoders_exhaustive(SCT_DECODER_COUNTS)
    if 'layout' in needed:
        checked += _check_clean_layout(SCT_LAYOUT_CASES)
    return checked


def small_case_test(part='all'):
    """Run the small-case tests of the families in SCT_FAMILIES and the shared-builder tests they need.
    part: 'all' (everything selected), 'shared', or one family name; 'coverage' is handled by the entrypoint
    (a traced 'all' run). Returns the number of checks; raises AssertionError on any wrong output, privacy
    failure, or claimed != built cost."""
    _sct_clear_caches()
    families = tuple(SCT_FAMILIES)
    assert part in ('all', 'shared') + families, ('unknown or unselected part', part, families)
    checked = 0
    if part in ('all', 'shared'):
        checked += _sct_shared_tests(families)
    for family in families:
        if part in ('all', family):
            test = globals().get(SCT_FAMILY_TESTS[family])
            assert test is not None, ('family test file missing', family)
            checked += test()
    return checked


# ----------------------------------------------------------------------------- branch coverage (line arcs)
def _sct_qualname(code):
    """Arc-table name of a code object; functions of the shared clean_digits.py get the prefix 'clean_digits.'."""
    shared = getattr(globals().get('cdg'), '__file__', None)
    return ('clean_digits.' if shared and code.co_filename == shared else '') + code.co_qualname


def _sct_scope_codes():
    """Code objects of the builders and cost functions: every function, method, nested function and
    comprehension defined in this file above the small-case test section."""
    import types
    # the test section: every function of rect.py / sym3.py / radius.py / this file (all names carry these prefixes)
    prefixes = ('_sl_', '_sct', '_check_', '_rect_', '_sym3', '_radius', '_rad_', 'rect_protocol', 'test_rect',
                'test_sym3', 'test_radius', 'rect_coverage', 'sym3_coverage', 'radius_coverage', 'small_case_test',
                'branch_coverage_report', 'sct_')
    filename = small_case_test.__code__.co_filename
    limit = min(v.__code__.co_firstlineno for k, v in list(globals().items())
                if k.startswith(prefixes) and hasattr(v, '__code__') and v.__code__.co_filename == filename)
    codes = set()

    shared = getattr(globals().get('cdg'), '__file__', None)   # shared clean_digits.py shipped beside this file

    def visit(code):
        if code in codes:
            return
        if not ((code.co_filename == filename and code.co_firstlineno < limit) or code.co_filename == shared):
            return
        codes.add(code)
        for const in code.co_consts:
            if isinstance(const, types.CodeType):
                visit(const)
    pool = list(globals().values()) + (list(vars(globals()['cdg']).values()) if shared else [])
    for value in pool:
        targets = [value]
        if isinstance(value, type):
            targets = list(vars(value).values())
        for target in targets:
            target = getattr(target, '__wrapped__', target)
            if isinstance(target, (staticmethod, classmethod)):
                target = target.__func__
            if isinstance(target, property):
                target = target.fget
            code = getattr(target, '__code__', None)
            if code is not None:
                visit(code)
    return codes


def _sct_traced(fn, *args, targets=None):
    """Run fn(*args) recording every executed line arc (function, from-line, to-line), lines relative to the
    function's first line, -1 = entry/exit, in the builder scope. Returns (result, arcs).
    With `targets` (a set of arcs), only those arcs are looked for: a function stops being traced once all of its
    target arcs have fired (much faster; the returned set then holds only fired targets)."""
    import sys
    codes = _sct_scope_codes()
    arcs = set()
    remaining = None
    if targets is not None:
        remaining = {}
        for arc in targets:
            remaining.setdefault(arc[0], set()).add(arc)
        codes = {code for code in codes if remaining.get(_sct_qualname(code))}

    def global_trace(frame, event, arg):
        code = frame.f_code
        if code not in codes:
            return None
        name, first, last = _sct_qualname(code), code.co_firstlineno, [-1]
        todo = remaining.get(name) if remaining is not None else None

        def local_trace(frame, event, arg):
            if event == 'line':
                line = frame.f_lineno - first
                arc = (name, last[0], line)
                last[0] = line
            elif event == 'return':
                arc = (name, last[0], -1)
            else:
                return local_trace
            if todo is None:
                arcs.add(arc)
            elif arc in todo:
                arcs.add(arc)
                todo.discard(arc)
                if not todo:
                    codes.discard(code)
                    return None
            return local_trace
        return local_trace
    old = sys.gettrace()
    sys.settrace(global_trace)
    try:
        result = fn(*args)
    finally:
        sys.settrace(old)
    return result, arcs


def _sct_listed_arcs():
    """Arcs fired while evaluating every listed native point (fresh caches per point), embedded below and
    regenerated by `branch_coverage_report(retrace=True)`; maps arc -> families ('R' rect, 'S' sym3, 'M' radius)."""
    table = {}
    for name, text in _SCT_LISTED_ARCS.items():
        for item in text.split():
            arc, fams = item.split(':')
            a, b = arc.split('>')
            table[(name, int(a), int(b))] = fams
    return table


def _sct_retrace_listed():
    """Recompute the listed-point arc table: trace native_points() (all listed points; caches cleared first),
    attributing each arc to the family whose constructor (rect_point 'R', sym_point 'S', radius_point 'M') is
    running. Slow (minutes); used to regenerate _SCT_LISTED_ARCS after any change to the builders."""
    import sys
    table = {}
    current = ['']
    originals = {name: globals()[name] for name in ('rect_point', 'sym_point', 'radius_point') if name in globals()}
    letters = {'rect_point': 'R', 'sym_point': 'S', 'radius_point': 'M'}

    def wrap(name):
        def wrapped(*args, **kwargs):
            outer = current[0]
            current[0] = letters[name]
            try:
                return originals[name](*args, **kwargs)
            finally:
                current[0] = outer
        return wrapped
    _sct_clear_caches()
    for name in originals:
        globals()[name] = wrap(name)
    try:
        codes = _sct_scope_codes()
        for name in originals:
            codes.discard(globals()[name].__code__)

        def global_trace(frame, event, arg):
            code = frame.f_code
            if code not in codes:
                return None
            qual, first, last = _sct_qualname(code), code.co_firstlineno, [-1]

            def local_trace(frame, event, arg):
                if event == 'line':
                    line = frame.f_lineno - first
                    key = (qual, last[0], line)
                    last[0] = line
                elif event == 'return':
                    key = (qual, last[0], -1)
                else:
                    return local_trace
                if current[0] and current[0] not in table.get(key, ''):
                    table[key] = ''.join(sorted(table.get(key, '') + current[0]))
                return local_trace
            return local_trace
        old = sys.gettrace()
        sys.settrace(global_trace)
        try:
            _SCT_NATIVE_POINTS()
        finally:
            sys.settrace(old)
    finally:
        globals().update(originals)
    return table


def _SCT_NATIVE_POINTS():
    """All listed native points (the package's native_points())."""
    return native_points()


def _sct_listed_arcs_literal(table):
    """Source text of _SCT_LISTED_ARCS for a table from _sct_retrace_listed()."""
    by_name = {}
    for (name, a, b), fams in sorted(table.items()):
        by_name.setdefault(name, []).append('%d>%d:%s' % (a, b, fams))
    lines = ['_SCT_LISTED_ARCS = {']
    for name, items in sorted(by_name.items()):
        chunks, cur = [], ''
        for item in items:
            if len(cur) + len(item) > 96:
                chunks.append(cur)
                cur = ''
            cur += (' ' if cur else '') + item
        chunks.append(cur)
        body = ('\n' + ' ' * 8).join(repr(c + ' ') for c in chunks)
        lines.append('    %r: (%s),' % (name, body))
    lines.append('}')
    return '\n'.join(lines) + '\n'


def branch_coverage_report(test_arcs=None, retrace=False):
    """Rows {branch, listed, families, test} for every line arc of the builder scope fired at a listed point
    or by small_case_test. `test_arcs` defaults to tracing a fresh small_case_test() run."""
    if test_arcs is None:
        _, test_arcs = _sct_traced(small_case_test)
    listed = _sct_retrace_listed() if retrace else _sct_listed_arcs()
    rows = []
    for arc in sorted(set(listed) | set(test_arcs)):
        rows.append({'branch': '%s:%d>%d' % arc, 'listed': arc in listed, 'families': listed.get(arc, ''),
                     'test': arc in test_arcs})
    return rows


def sct_coverage_summary(rows):
    """Per-function summary of branch_coverage_report rows: {function: [listed arcs, listed arcs fired by the
    test, extra arcs fired only by the test]} plus the list of listed arcs the test misses (must be empty)."""
    summary, missing = {}, []
    for row in rows:
        name = row['branch'].rsplit(':', 1)[0]
        entry = summary.setdefault(name, [0, 0, 0])
        if row['listed']:
            entry[0] += 1
            entry[1] += int(row['test'])
            if not row['test']:
                missing.append(row['branch'])
        else:
            entry[2] += 1
    return summary, missing


def sct_entrypoint_small_case_test(req):
    """Body of the stdin entrypoint's "small_case_test" mode.
    part 'all' (default): every selected test, untraced; reports passed and the number of checks.
    part 'coverage': the same tests under the line-arc tracer; reports and asserts branches_covered (every arc
    of _SCT_LISTED_ARCS fired), with a per-function summary.
    Any other part ('shared' or a family): that part alone, untraced."""
    import time
    part = req.get('part', 'all')
    start = time.time()
    out = {'mode': 'small_case_test', 'part': part, 'families': list(SCT_FAMILIES)}
    if part != 'coverage':
        out['checked'] = small_case_test(part)
        out['passed'] = True
        out['seconds'] = round(time.time() - start, 1)
        return out
    checked, arcs = _sct_traced(small_case_test, 'all', targets=set(_sct_listed_arcs()))
    rows = branch_coverage_report(arcs)
    summary, missing = sct_coverage_summary(rows)
    out.update({'passed': True, 'checked': checked,
                'listed_arcs': sum(1 for r in rows if r['listed']),
                'listed_arcs_fired_by_test': sum(1 for r in rows if r['listed'] and r['test']),
                'branch_coverage': {name: {'listed': v[0], 'covered': v[1]}
                                    for name, v in sorted(summary.items()) if v[0]},
                'uncovered': missing, 'branches_covered': not missing,
                'seconds': round(time.time() - start, 1)})
    assert not missing, ('listed arcs not exercised by small_case_test', missing[:20])
    return out


# Line arcs fired while evaluating every listed native point (fresh caches per point), on this file's code;
# "function": "from>to:families" with lines relative to the function's first line (-1 = entry / exit) and
# families R (rect_point), S (sym_point), M (radius_point). Regenerate with
# print(_sct_listed_arcs_literal(_sct_retrace_listed())) after any change to the code above the tests.
_SCT_LISTED_ARCS = {
    'Circuit.__init__': ('-1>1:R 1>2:R 2>3:R 3>-1:R '),
    'Circuit.input': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>-1:R '),
    'Circuit.size': ('-1>2:R 2>3:R 3>4:R 3>14:R 4>5:R 5>7:R 7>8:R 8>9:R 9>11:R 11>3:R 14>-1:R '),
    'Circuit.size.<locals>.<genexpr>': ('-1>0:R 0>-1:R 0>0:R '),
    'Circuit.size.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'CleanLayout.__init__': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>5:R 5>6:R 6>-1:R '),
    'CleanLayout.add_tile_class': ('-1>1:R 1>3:R 3>4:R 4>5:R 5>6:R 6>10:R 10>12:R 12>13:R 13>15:R 15>16:R 15>48:R 16>17:R 17>18:R '
        '18>19:R 19>20:R 20>15:R 48>53:R 53>-1:R '),
    'CleanLayout.add_tile_class.<locals>.<genexpr>': ('-1>0:R 0>-1:R '),
    'CleanLayout.add_tile_class.<locals>.<lambda>': ('-1>0:R 0>-1:R '),
    'CleanLayout.decoder_gates': ('-1>1:R 1>2:R 2>10:R 10>-1:R '),
    'CleanLayout.finish': ('-1>1:R 1>2:R 2>3:R 3>-1:R '),
    '_Namespace.__getattr__': ('-1>1:R 1>2:R 2>-1:R '),
    'axis_product': ('-1>1:R 1>-1:R '),
    'axis_product.<locals>.<genexpr>': ('-1>0:R 0>-1:R '),
    'ceil_div': ('-1>1:R 1>-1:R '),
    'classes': ('-1>1:R 1>2:R 2>3:R 3>-1:R '),
    'clean_digits.IR.__init__': ('-1>1:R 1>2:R 2>3:R 3>-1:R '),
    'clean_digits._count': ('-1>1:R 1>2:R 2>3:R 3>-1:R '),
    'clean_digits._count.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'clean_digits._digits_ir': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>5:R 4>13:R 5>6:R 5>9:R 6>7:R 7>4:R 9>10:R 10>11:R 11>12:R 12>4:R '
        '13>-1:R '),
    'clean_digits._divide': ('-1>2:R 2>3:R 3>4:R 4>-1:R '),
    'clean_digits._emit': ('-1>4:R 4>5:R 5>6:R 6>7:R 7>17:R 17>18:R 18>19:R 18>21:R 19>18:R 21>22:R 22>23:R 23>24:R 23>25:R '
        '24>23:R 25>36:R 36>37:R 37>38:R 37>49:R 38>41:R 41>44:R 44>45:R 45>48:R 48>37:R 49>-1:R '),
    'clean_digits._emit.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'clean_digits._emit.<locals>.<setcomp>': ('-1>0:R 0>-1:R '),
    'clean_digits.ceil_div': ('-1>1:R 1>-1:R '),
    'clean_digits.decode_size': ('-1>2:R 2>4:R 4>6:R 6>8:R 8>9:R 9>10:R 10>11:R 11>12:R 12>14:R 14>16:R 16>-1:R '),
    'clean_digits.digits': ('-1>3:R 3>4:R 4>5:R 5>6:R 6>7:R 6>8:R 7>6:R 8>9:R 9>10:R 10>11:R 11>12:R 12>13:R 13>14:R 13>18:R '
        '14>15:R 15>16:R 16>17:R 17>13:R 18>-1:R '),
    'clean_digits.digits.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R 0>1:R 1>0:R '),
    'clean_digits.digits_size': ('-1>1:R 1>2:R 2>4:R 4>7:R 7>-1:R '),
    'clean_digits.digits_size.<locals>.f': ('-1>1:R 1>2:R 2>-1:R '),
    'clean_digits.digits_size.<locals>.f.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'clean_digits.effective_sizes': ('-1>3:R 3>4:R 4>5:R 4>7:R 5>6:R 6>4:R 7>-1:R '),
    'clean_digits.width': ('-1>1:R 1>-1:R '),
    'digit_query_gates': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>5:R 5>6:R 5>11:R 6>7:R 6>8:R 7>5:R 8>10:R 10>5:R 11>-1:R '),
    'digit_query_gates.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'generators': ('-1>1:R 1>-1:R '),
    'generators.<locals>.<genexpr>': ('-1>0:R 0>-1:R '),
    'inverse': ('-1>1:R 1>-1:R '),
    'inverse.<locals>.<genexpr>': ('-1>0:R 0>-1:R 0>0:R '),
    'point': ('-1>1:R 1>-1:R 1>2:R 2>1:R '),
    'rect_tables': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>5:R 5>10:R 10>11:R 10>33:R 11>12:R 12>13:R 13>14:R 14>15:R 15>10:R '
        '15>16:R 16>17:R 17>18:R 18>19:R 19>20:R 20>21:R 21>15:R 33>34:R 34>35:R 35>37:R 37>-1:R '),
    'rect_tables.<locals>.<genexpr>': ('-1>0:R 0>-1:R '),
    'rect_tables.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'server': ('-1>1:R 1>-1:R '),
    'setup_rect': ('-1>1:R 1>2:R 2>3:R 3>-1:R 3>4:R 4>3:R '),
    'setup_rect.<locals>.<genexpr>': ('-1>0:R 0>-1:R 0>0:R 0>1:R 0>2:R 1>2:R 2>0:R '),
    'setup_rect.<locals>.<genexpr>.<genexpr>': ('-1>-1:R -1>0:R 0>-1:R '),
    'setup_rect.<locals>.<listcomp>': ('-1>0:R 0>-1:R 0>0:R '),
    'stripes_of': ('-1>1:R -1>4:R 1>2:R 2>3:R 3>-1:R 4>-1:R '),
    'subsets': ('-1>1:R 1>-1:R '),
    'tensor_plan': ('-1>1:R 1>2:R 2>3:R 3>4:R 4>5:R 5>6:R 6>7:R 7>9:R 9>11:R 11>14:R 14>15:R 15>16:R 16>17:R 16>24:R '
        '17>18:R 18>16:R 24>-1:R '),
    'tensor_plan.<locals>.<genexpr>': ('-1>0:R 0>-1:R 0>0:R '),
}


# ============================================================================ 4. the native points of this submission

SIZE_K = 9   # grid size n = 10^9

# Each entry: (point id, constructor, positional arguments, keyword arguments). The constructors are the
# cost theorem above (rect_point; its counts are proved in proof.md, section 3, exact costs in section 3.5).
POINTS = [
    ('p01', 'rect_point', [[30518], 'tab', [1454], 32768, 'stripes', True, 32768], {}),
    ('p02', 'rect_point', [[30518], 'tab', [2671], 32768, 'stripes', True, 32768], {}),
    ('p03', 'rect_point', [[30518], 'tab', [3338], 32768, 'stripes', True, 32768], {}),
    ('p04', 'rect_point', [[30518], 'tab', [4578], 32768, 'stripes', True, 32768], {}),
    ('p05', 'rect_point', [[30518], 'tab', [7630], 32768, 'stripes', True, 32768], {}),
]


def native_points(grid_sizes=None, cap=None, w=BLOCK):
    """The native points this submission declares at n = 10^SIZE_K (padding or copies are applied by the board)."""
    constructors = {name: globals()[name] for name in ('rect_point', 'sym_point', 'radius_point') if name in globals()}
    result = []
    for pid, name, args, kwargs in POINTS:
        record = constructors[name](*args, **kwargs)
        record['id'] = pid
        result.append(record)
    return result


def _reference_D(n, m):
    """D(n, m) of rules.md section 5.2: live gates of the reference divider rc.divmod_constant on index_width(n) bits."""
    circuit = rc.Circuit()
    x = [circuit.input() for _ in range(rc.index_width(n))]
    q, r = rc.divmod_constant(circuit, x, m)
    return circuit.size(q + r)


def _select(point, copies):
    """Sel(X, k) of rules.md section 5.2, with M(k, b) = 3 (k - 1) b."""
    if copies == 1:
        return point['GR']
    ca1, ca2 = point['servers'][0]['Ca'], point['servers'][1]['Ca']
    first = point['GR'] + 3 * (copies - 1) * ca1 + 3 * (copies - 1) * ca2
    second = copies * point['GR'] + 3 * (copies - 1)
    return min(first, second)


def converted(point, n):
    """The candidate the board derives at grid size n (rules.md sections 4.2, 5.1, 5.2): padding when n0 >= n, else
    ceil(n / n0) copies sharing one query. Returns (kind, {W, S, C, L, P})."""
    servers = point['servers']
    if point['n0'] >= n:
        kind, rows, L = 'pad', servers, point['GQ'] + point['GR']
    else:
        kind = 'copies'
        copies = -(-n // point['n0'])
        rows = []
        for s in servers:
            aligned = BLOCK * (-(-s['S'] // BLOCK))
            rows.append(dict(S=(copies - 1) * aligned + s['S'], R=copies * s['R'], GA=copies * s['GA'],
                             GP=copies * s['GP'], Cq=s['Cq'], Ca=copies * s['Ca']))
        L = point['GQ'] + _reference_D(n, point['n0']) + _select(point, copies)
    scores = dict(W=max(BLOCK * s['R'] + s['GA'] for s in rows), S=max(s['S'] for s in rows),
                  C=max(s['Cq'] + s['Ca'] for s in rows), L=L, P=max(s['S'] + s['GP'] for s in rows))
    return kind, scores


def _encode(point):
    s1, s2 = point['servers']
    return {
        'id': point['id'], 'n0': str(point['n0']),
        's1': [str(s1[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
        's2': [str(s2[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
        'gq': str(point['GQ']), 'gr': str(point['GR']),
        'kc': 'p' if point['kc'] == 'perfect' else str(point['kc']),
        'kp': 'p' if point['kp'] == 'perfect' else str(point['kp']),
    }


def _certify_real_size_all_wire():
    """Real-size §5(3) arbitrary-wire padding check for all declared n = 10^9 points.
    Runs inside small_case_test (part='coverage') after branch tracing."""
    pts_checked = []
    seen_K = {}
    for pid, name, args, kwargs in POINTS:
        assert name == 'rect_point', name
        sizes, mode, chunks, lanes, layout, short, blk = args
        assert mode == 'tab' and layout == 'stripes' and short is True and blk == BLOCK
        assert len(sizes) == 1 and len(chunks) == 1
        K, M, k = sizes[0], chunks[0], lanes
        assert K >= 5 and 2 <= M <= K and k >= BLOCK and (k % BLOCK) == 0 and (k & (k - 1)) == 0
        # 1. Digit circuit has 0 gates (power-of-two strand count k)
        assert cdg_digits_size(rc, (k, K), None, [False, True]) == 0
        # 2. All stripes are full (layout_gates == 0, single root)
        rec = rect_point(*args, **kwargs)
        assert rec['servers'][0]['GA'] == (M - 1) * k + (K - 2)
        # 3. Exhaustive all-wire check on the real-size reduced decoder for K
        if K not in seen_K:
            c = Circuit()
            W = (K - 1).bit_length()
            inp = [c.input() for _ in range(W)]
            oh = cdg.decode(rc, c, inp, K, reduced=True)
            outs = [w for w in oh if w is not None]
            reach = set()
            stack = [w for w in outs if w >= 0]
            while stack:
                u = stack.pop()
                if u in reach:
                    continue
                reach.add(u)
                nd = c.nodes[u]
                if nd[0] == 'g':
                    if nd[2] >= 0:
                        stack.append(nd[2])
                    if nd[3] >= 0:
                        stack.append(nd[3])
                elif nd[0] == 'not':
                    if nd[1] >= 0:
                        stack.append(nd[1])
            order = sorted(reach)
            gates = [u for u in order if c.nodes[u][0] in ('g', 'not')]
            assert len(gates) == cdg_decode_size(K, reduced=True)
            assert all(c.nodes[u][0] == 'g' for u in gates)
            mask = (1 << K) - 1
            vals = {ZERO: 0, ONE: mask}
            for b, w in enumerate(inp):
                blk_pat = ((1 << (1 << b)) - 1) << (1 << b)
                period = 1 << (b + 1)
                v = blk_pat
                cur = period
                while cur < K:
                    v |= (v << cur)
                    cur <<= 1
                vals[w] = v & mask
            for u in gates:
                _, tbl, a, b = c.nodes[u]
                va, vb = vals[a], vals[b]
                na, nb = mask ^ va, mask ^ vb
                res = 0
                if tbl & 1:
                    res |= na & nb
                if tbl & 2:
                    res |= na & vb
                if tbl & 4:
                    res |= va & nb
                if tbl & 8:
                    res |= va & vb
                vals[u] = res
            seen = {0: ZERO}
            for u in inp + gates:
                v = vals[u]
                canon = v if (v & 1) == 0 else (mask ^ v)
                assert canon not in seen, (u, seen[canon])
                seen[canon] = u
            # Exact exhaustive ODC check on all index-0 nodes N(0, 1..W-2)
            children = {u: [] for u in order}
            for u in gates:
                _, _, a, b = c.nodes[u]
                if a >= 0:
                    children[a].append(u)
                if b >= 0 and b != a:
                    children[b].append(u)
            out_set = set(outs)
            all_wires = [ZERO, ONE] + inp + gates
            zero_nodes_checked = 0
            for t in range(1, W - 1):
                step = 1 << (t + 1)
                tv = 0
                for d in range(0, K, step):
                    tv |= (1 << d)
                g = next((u for u in gates if vals[u] == tv), None)
                if g is None:
                    continue
                zero_nodes_checked += 1
                desc = {g}
                q = [g]
                while q:
                    u = q.pop()
                    for ch in children[u]:
                        if ch not in desc:
                            desc.add(ch)
                            q.append(ch)
                ds = sorted(desc)
                pvals = {g: mask ^ vals[g]}
                for u in ds[1:]:
                    _, tbl, a, b = c.nodes[u]
                    va = pvals.get(a, vals[a])
                    vb = pvals.get(b, vals[b])
                    na, nb = mask ^ va, mask ^ vb
                    res = 0
                    if tbl & 1:
                        res |= na & nb
                    if tbl & 2:
                        res |= na & vb
                    if tbl & 4:
                        res |= va & nb
                    if tbl & 8:
                        res |= va & vb
                    pvals[u] = res
                obs = 0
                for o in ds:
                    if o in out_set:
                        obs |= (pvals[o] ^ vals[o])
                assert obs != 0
                vg = vals[g]
                for w in all_wires:
                    if w in desc:
                        continue
                    diff = (vg ^ vals[w]) & obs
                    assert diff != 0 and diff != obs, (t, g, w)
            seen_K[K] = {
                'K': K, 'decoder_gates': len(gates), 'exhaustive_digits': K,
                'dups': 0, 'zero_nodes_checked': zero_nodes_checked, 'flagged': 0,
            }
        pts_checked.append(pid)
    return {'passed': True, 'points': pts_checked, 'decoders': list(seen_K.values())}


# --- Yukon initial-run entrypoint (stdin JSON -> stdout JSON) ---
def _yukon_entrypoint():
    import json as _json
    import sys as _sys
    raw = _sys.stdin.read().strip()
    req = _json.loads(raw) if raw else {'mode': 'size', 'k': SIZE_K}
    mode = req.get('mode')
    if mode == 'small_case_test':
        if req.get('part') == 'certify':
            print(_json.dumps({'mode': 'small_case_test', 'part': 'certify', 'real_size_padding_cert': _certify_real_size_all_wire()}))
            return
        res = sct_entrypoint_small_case_test(req)
        if req.get('part') == 'coverage':
            res['real_size_padding_cert'] = _certify_real_size_all_wire()
        print(_json.dumps(res))
    elif mode == 'size':
        k = int(req['k'])
        if k != SIZE_K:
            raise ValueError('this submission declares points for n = 10^%d only' % SIZE_K)
        out = []
        for p in native_points():
            row = _encode(p)
            kind, scores = converted(p, 10 ** k)
            row['conversion'] = kind
            row['scores'] = {name: str(value) for name, value in scores.items()}
            out.append(row)
        print(_json.dumps({'mode': 'size', 'k': k, 'count': len(out), 'pts': out}))
    else:
        raise ValueError('unknown mode: %r' % (mode,))


if __name__ == '__main__':
    _yukon_entrypoint()
