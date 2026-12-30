"""Cost script (rules.md revision 6.4): the group-triple cubic scheme with precomputed subset sums and a shared zero
block.  A two-server
degree-3 partial-derivative PIR scheme over the 3-subsets of g groups of K = 2^k variables (client as in the
group-triple scheme), whose servers store subset-XOR records (Beimel-Ishai-Malkin preprocessing) and one zero block,
and answer with block reads at computed addresses (the zero block when a block of query bits is 0).

Standard library only, exact integers, deterministic.

Parameters: integers g >= 3, k >= 1, 1 <= G <= K, with C(g-1, 2) K^2 >= w.  K = 2^k, T = C(g, 3), m = g K variables, n0 = T K^3 bits.
Index i = t K^3 + c K^2 + b K + a (a, b, c < K: wiring; t < T: the colex rank of {u < v < w}); its monomial is
z_{u,a} z_{v,b} z_{w,c} (variable (j, o) is position p = j K + o).  f(z) = XOR_i x_i * monomial_i.
Query: z uniform (m coins); server 1 gets z, server 2 gets z XOR v (v = indicator of the 3 variables of i).
Answer: A[p] = f(z') XOR f(z' XOR e_p) for every p (m bits).
Reconstruction: XOR_{p} v_p (A1[p] XOR A2[p]) = x_i.
Server side: block 0 is the zero block.  The K offsets of a group are split into G balanced blocks (bsizes); for
every block h and non-empty subset T of it the servers store Y1_{W,h,T}[j K^2 + b K + a] = XOR_{c in T} x[t_j, c, b, a] over the triples t_j with largest
group W, and Y2_{U,h,T}[j K^2 + c K + b] = XOR_{a in T} x[t_j, c, b, a] over the triples with smallest group U, as
runs of 2^{s_h} - 1 blocks from block 1 (record T at run start + T - 1; structure 2 first; the store ends at its
last record bit).  One read per (record, block, part) at address 0 if the block's query bits T are 0 and
start + T - 1 otherwise (build_addr_run: constant base + computed offset; gates shared per (variable group, block)
by both structures); Q_t = XOR of structure-1 reads, Z_t = XOR of
structure-2 reads; A[u,a] ^= z_{v,b} Q_t[b][a], A[v,b] ^= z_{u,a} Q_t[b][a], A[w,c] ^= z_{v,b} Z_t[c][b].
Per server (both identical, w = 32768), with M = sum_W ceil(C(W,2) K^2 / w) + sum_U ceil(C(g-1-U,2) K^2 / w),
Sigma = sum_h (2^{s_h} - 1), Pi = sum_h (2^{s_h} - s_h - 1), A = gp_addr_total (address gates):
    S = w (1 + Sigma M) - (w m1(g-1) - C(g-1,2) K^2),  R = B = G M,  U = 2 G T K^2  (B, U worst cases)
    G_A = T K^2 (2 G + 4) - m + A,  G_P = 2 Pi T K^2,  C_q = C_a = m
Client:
    G_Q = the gates of build_query(g, k) that feed an output (procedure-defined count, rules section 3)
    G_R = 3 m - 1
Errors: perfect correctness, perfect privacy.

Modes (stdin JSON): small_case_test (client tests as in the group-triple scheme; precomputed store / answer
circuits with every computed read address checked: exhaustive, linearity-exhaustive and sampled checks with exact
scans; closed forms; address subcircuits), listed_point_certificate (every address subcircuit of the listed points,
unranking block on every valid t, branch coverage, query and reconstruction certificates), size.
"""
from math import comb

W = 32768
ZERO, ONE = -1, -2


# ----------------------------------------------------------------------------- gate builder
class Circuit:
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


def eval_table(t, a, b, mask):
    out = 0
    if t & 1: out |= ~a & ~b
    if t & 2: out |= ~a & b
    if t & 4: out |= a & ~b
    if t & 8: out |= a & b
    return out & mask


def evaluate_sliced(c, columns, outputs, mask, override=None):
    """Bit-sliced evaluation; columns maps input node -> int column.  override: {node: column}."""
    val = {ZERO: 0, ONE: mask}
    val.update(columns)
    for v, nd in enumerate(c.nodes):
        if override and v in override:
            val[v] = override[v]
            continue
        if nd[0] == "g":
            val[v] = eval_table(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[v] = ~val[nd[1]] & mask
    return [val[o] for o in outputs], val




# ----------------------------------------------------------------------------- signed literals
# A literal is (wire, pol): pol = 1 means the wire, pol = 0 its negation.  Constants are (ONE, 1) and (ZERO, 1).
L1, L0 = (ONE, 1), (ZERO, 1)


def is_const(p):
    return p[0] in (ZERO, ONE)


def cval(p):
    return (1 if p[0] == ONE else 0) ^ (1 - p[1])


def NEG(p):
    if is_const(p):
        return L0 if cval(p) else L1
    return (p[0], 1 - p[1])


def lg(c, table, p, q):
    """The two-input function `table` (bit 2*X + Y gives f(X, Y)) of the literals p, q, as a literal.  Literal
    polarities are absorbed into the truth table of the single gate built; constants and degenerate tables fold
    (Circuit.gate).  A result that is a negated wire is returned as a negative literal, never as a NOT gate."""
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


def AND(c, p, q): return lg(c, 0b1000, p, q)
def OR(c, p, q): return lg(c, 0b1110, p, q)
def XOR(c, p, q): return lg(c, 0b0110, p, q)


def build_rdecoder(c, bits, K):
    """Minterm literals [bits = v], v = 0 .. K-1, for literal inputs bits (k = len(bits) >= 1, 2^(k-1) < K <= 2^k).
    k = 1: the literals NOT b0, b0 (no gate).  k >= 2: lo = ceil(k/2) low bits (full decoder), hi = k - lo high bits
    (decoder for ceil(K / 2^lo) values), and one AND per v < K."""
    k = len(bits)
    assert k >= 1 and (1 << (k - 1)) < K <= (1 << k)
    if k == 1:
        return [NEG(bits[0]), bits[0]]
    lo = (k + 1) // 2
    Lo = build_rdecoder(c, bits[:lo], 1 << lo)
    Hi = build_rdecoder(c, bits[lo:], -(-K // (1 << lo)))
    return [AND(c, Lo[v & ((1 << lo) - 1)], Hi[v >> lo]) for v in range(K)]


def Dec(k):
    if k == 1:
        return 0
    lo = (k + 1) // 2
    return (1 << k) + Dec(lo) + Dec(k - lo)


# ----------------------------------------------------------------------------- parameters
def params_ok(g, k):
    return g >= 3 and k >= 1


def dims(g, k):
    K = 1 << k
    T = comb(g, 3)
    return K, T, T * K ** 3, g * K          # K, T, n0, m


_TRIPLES = {}


def triples(g):
    """All 3-subsets {u < v < w} of [g] in colex order: rank t = u + C(v, 2) + C(w, 3)."""
    if g not in _TRIPLES:
        _TRIPLES[g] = [(u, v, w) for w in range(2, g) for v in range(1, w) for u in range(v)]
    return _TRIPLES[g]


# ----------------------------------------------------------------------------- client: unranking
def ge_const(c, xs, C):
    """[int(xs) >= C] for literal bits xs (least significant first): carry-out of xs + (2^n - C), as a ripple of
    OR (constant bit 1) / AND (constant bit 0) gates; constant carries fold."""
    n = len(xs)
    if C <= 0:
        return L1
    if C >= (1 << n):
        return L0
    kb = (1 << n) - C
    carry = L0
    for j in range(n):
        carry = OR(c, xs[j], carry) if (kb >> j) & 1 else AND(c, xs[j], carry)
    return carry


def sub_lits(c, xs, ss, width):
    """Low `width` bits of int(xs) - int(ss) (literal bits, least significant first; the true difference is known to
    lie in [0, 2^width)).  Ripple borrow subtractor: d = x XOR s XOR br, br' = (NOT x AND s) OR (NOT(x XOR s) AND br)."""
    out, br = [], L0
    for j in range(width):
        x = xs[j] if j < len(xs) else L0
        s = ss[j] if j < len(ss) else L0
        h = XOR(c, x, s)
        out.append(XOR(c, h, br))
        if j + 1 < width:
            br = OR(c, AND(c, NEG(x), s), AND(c, NEG(h), br))
    return out


def onehot_from_thresholds(c, G, lo, hi):
    """Given threshold literals G[j] = [y >= j-th threshold] for j = lo+1 .. hi (monotone in j), return the one-hot
    literals [y in class j] for j = lo .. hi: class lo is NOT G[lo+1], class hi is G[hi], others G[j] AND NOT G[j+1]."""
    if lo == hi:
        return {lo: L1}
    out = {lo: NEG(G[lo + 1]), hi: G[hi]}
    for j in range(lo + 1, hi):
        out[j] = AND(c, G[j], NEG(G[j + 1]))
    return out


def select_const_bits(c, onehot, value, width):
    """Bits of value(j) for the selected j of a one-hot literal family: bit e is the OR of onehot[j] over the j whose
    value has bit e set (OR chain)."""
    bits = []
    for e in range(width):
        acc = L0
        for j in sorted(onehot):
            if (value(j) >> e) & 1:
                acc = onehot[j] if acc == L0 else OR(c, acc, onehot[j])
        bits.append(acc)
    return bits


def build_unrank3(c, tb, g):
    """t (literal bits tb) -> one-hot literals U[u], V[v], W[w] of the colex 3-subset {u < v < w} with
    t = u + C(v, 2) + C(w, 3), and the membership literals Mb[j] = [j in {u, v, w}] (OR of the role literals) for
    the groups j with at least two possible roles.  Valid inputs: 0 <= t < C(g, 3)."""
    Gw = {j: ge_const(c, tb, comb(j, 3)) for j in range(3, g)}
    W = onehot_from_thresholds(c, Gw, 2, g - 1)
    n1 = max(1, (comb(g - 1, 2) - 1).bit_length())
    r1 = sub_lits(c, tb, select_const_bits(c, W, lambda j: comb(j, 3), len(tb)), n1)
    Gv = {j: ge_const(c, r1, comb(j, 2)) for j in range(2, g - 1)}
    V = onehot_from_thresholds(c, Gv, 1, g - 2)
    n2 = max(1, (g - 3).bit_length())
    r2 = sub_lits(c, r1, select_const_bits(c, V, lambda j: comb(j, 2), n1), n2)
    Gu = {j: ge_const(c, r2, j) for j in range(1, g - 2)}
    U = onehot_from_thresholds(c, Gu, 0, g - 3)
    Mb = {}
    for j in range(g):
        roles = [d[j] for d in (U, V, W) if j in d]
        if len(roles) >= 2:
            acc = roles[0]
            for r in roles[1:]:
                acc = OR(c, acc, r)
            Mb[j] = acc
    return U, V, W, Mb


# ----------------------------------------------------------------------------- client: query
def build_query(g, k):
    """Inputs: the index (ell wires: a = low k bits, b = next k, c = next k, t = the rest) and m coins z.
    Outputs: q2 = z XOR v (m wires) and the client state v (m literals), v = indicator of the 3 variables
    (u, a), (v, b), (w, c) of the index's monomial.  q1 = z is wiring."""
    K, T, n0, m = dims(g, k)
    c = Circuit()
    ell = max(1, (n0 - 1).bit_length())
    idx = [c.input() for _ in range(ell)]
    z = [c.input() for _ in range(m)]
    lit = [(u, 1) for u in idx]
    A, B, Cc, tb = lit[:k], lit[k:2 * k], lit[2 * k:3 * k], lit[3 * k:]
    U, V, Wd, Mb = import_unrank3(c, tb, g)
    DA, DB, DC = build_rdecoder(c, A, K), build_rdecoder(c, B, K), build_rdecoder(c, Cc, K)
    v = []
    for j in range(g):
        roles = []
        if j in U:
            roles.append((U[j], A, DA))
        if j in V:
            roles.append((V[j], B, DB))
        if j in Wd:
            roles.append((Wd[j], Cc, DC))
        if len(roles) == 1:
            r, _, D = roles[0]
            v += [AND(c, r, D[o]) for o in range(K)]
            continue
        O = []
        for e in range(k):
            acc = L0
            for r, off, _ in roles:
                t_ = AND(c, r, off[e])
                acc = t_ if acc == L0 else OR(c, acc, t_)
            O.append(acc)
        D = build_rdecoder(c, O, K)
        v += [AND(c, Mb[j], D[0])] + D[1:]
    q2 = []
    for p in range(m):
        q = XOR(c, (z[p], 1), v[p])
        assert q[1] == 1
        q2.append(q[0])
    return c, idx, z, q2, v


# ----------------------------------------------------------------------------- server: answer
# ----------------------------------------------------------------------------- client: reconstruction
def build_reconstruct(g, k, vpol):
    """Inputs: the state wires s[p] (literal polarity vpol[p]: v_p = s_p if vpol[p] else NOT s_p) and the answers
    A1, A2 (m wires each).  Output XOR_p v_p AND (A1_p XOR A2_p), with a balanced XOR tree."""
    K, T, n0, m = dims(g, k)
    c = Circuit()
    s = [c.input() for _ in range(m)]
    A1 = [c.input() for _ in range(m)]
    A2 = [c.input() for _ in range(m)]
    terms = []
    for p in range(m):
        Vp = XOR(c, (A1[p], 1), (A2[p], 1))
        terms.append(AND(c, (s[p], vpol[p]), Vp))
    while len(terms) > 1:
        nxt = [XOR(c, terms[i], terms[i + 1]) for i in range(0, len(terms) - 1, 2)]
        if len(terms) % 2:
            nxt.append(terms[-1])
        terms = nxt
    assert terms[0][1] == 1
    return c, s, A1, A2, terms[0][0]


# ----------------------------------------------------------------------------- exact counts
def GR(g, k):
    return 3 * dims(g, k)[3] - 1


_GQ = {}


def GQ(g, k):
    """Procedure-defined count: the gates of build_query(g, k) that feed an output (q2 or the state)."""
    if (g, k) not in _GQ:
        c, idx, z, q2, v = build_query(g, k)
        _GQ[(g, k)] = c.size(q2 + [u for u, _ in v if not is_const((u, 1))])
    return _GQ[(g, k)]


PARAMS = [(58, 5)]          # the client parameters (g, k) of the listed points GP_PARAMS


def native_points():
    return [gp_point(*q) for q in GP_PARAMS]


# ----------------------------------------------------------------------------- exact pruning of the unranking block
def _cols_eval(c, cols, mask):
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for i, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[i] = eval_table(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[i] = ~val[nd[1]] & mask
    return val


def find_removable(c, cols, outs, mask, collect=False, skip=()):
    """Exact single-gate scan of circuit c over the executions given by the input columns `cols` (bit-sliced),
    with output wires `outs`.  Returns (g, literal) for the first gate (in node order) that can be removed by
    connecting its consumers to a constant, to one of its inputs (possibly negated), or to another existing
    non-descendant wire (possibly negated) without changing any output on any given execution; None if there is
    no such gate (collect=True: the list of all such gates).  Event-driven: after a replacement only changed values
    are propagated, in topological order."""
    found = []
    import heapq
    val = _cols_eval(c, cols, mask)
    reach = c.reachable(outs)
    cons = {v: [] for v in reach}
    for v in reach:
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in nd[2:]:
                if u >= 0:
                    cons[u].append(v)
    outset = set(outs)
    byval = {}
    for v in sorted(reach):
        byval.setdefault(val[v], []).append(v)

    def unchanged(g, rep):
        if rep == val[g]:
            return True
        if g in outset:
            return False
        new = {g: rep}
        heap = list(cons[g])
        heapq.heapify(heap)
        seen = set()
        while heap:
            y = heapq.heappop(heap)
            if y in seen:
                continue
            seen.add(y)
            nd = c.nodes[y]
            v = eval_table(nd[1], new.get(nd[2], val[nd[2]]), new.get(nd[3], val[nd[3]]), mask)
            if v != val[y]:
                if y in outset:
                    return False
                new[y] = v
                for z in cons[y]:
                    heapq.heappush(heap, z)
        return True

    for g in sorted(reach):
        nd = c.nodes[g]
        if nd[0] != "g" or g in skip:
            continue
        a, b = nd[2], nd[3]
        for rep, lit in ((0, L0), (mask, L1), (val[a], (a, 1)), (~val[a] & mask, (a, 0)),
                         (val[b], (b, 1)), (~val[b] & mask, (b, 0))):
            if unchanged(g, rep):
                if not collect:
                    return g, lit
                found.append((g, lit))
                break
        else:
            lit = None
        if collect and found and found[-1][0] == g:
            continue
        cands = [(u, 1) for u in byval.get(val[g], []) if u != g] + [(u, 0) for u in byval.get(~val[g] & mask, [])]
        if cands:
            desc, st = set(), [g]
            while st:
                v = st.pop()
                for y in cons[v]:
                    if y not in desc:
                        desc.add(y)
                        st.append(y)
            for u, pol in cands:
                if u not in desc:
                    if not collect:
                        return g, (u, pol)
                    found.append((g, (u, pol)))
                    break
    return found if collect else None


def rebuild(c, inputs, outs, subst):
    """Copy the part of c that feeds the output literals `outs` into a fresh Circuit, connecting the consumers of
    every gate in `subst` to its replacement literal instead (constant folding / merging re-applied).  Returns
    (new circuit, new inputs, new output literals)."""
    import sys
    sys.setrecursionlimit(100000)
    n = Circuit()
    m = {}
    for u in inputs:
        m[u] = (n.input(), 1)
    memo = {}

    def lit(l):
        if is_const(l):
            return l
        r = node(l[0])
        return r if l[1] else NEG(r)

    def node(u):
        if u in memo:
            return memo[u]
        if u in subst:
            r = lit(subst[u])
        elif u in m:
            r = m[u]
        else:
            nd = c.nodes[u]
            r = lg(n, nd[1], node(nd[2]), node(nd[3]))
        memo[u] = r
        return r

    new_outs = [lit(l) for l in outs]
    return n, [m[u][0] for u in inputs], new_outs


def build_unrank3_pruned(g):
    """The unranking block of build_unrank3 on its own (inputs: the b = bitlen(C(g,3) - 1) bits of t), pruned
    exactly over every valid t < C(g, 3): repeatedly remove the first removable gate (find_removable) until none
    is left.  Returns (circuit, t input wires, U, V, W, M) with dicts of literals."""
    T = comb(g, 3)
    nb = max(0, (T - 1).bit_length())
    c = Circuit()
    tb = [c.input() for _ in range(nb)]
    U, V, Wd, Mb = build_unrank3(c, [(u, 1) for u in tb], g)
    keys = ([("U", j) for j in sorted(U)] + [("V", j) for j in sorted(V)] + [("W", j) for j in sorted(Wd)]
            + [("M", j) for j in sorted(Mb)])
    outs = ([U[j] for j in sorted(U)] + [V[j] for j in sorted(V)] + [Wd[j] for j in sorted(Wd)]
            + [Mb[j] for j in sorted(Mb)])
    mask = (1 << T) - 1
    while True:
        cols = {u: sum(1 << t for t in range(T) if (t >> j) & 1) for j, u in enumerate(tb)}
        ow = [l[0] for l in outs if not is_const(l)]
        r = find_removable(c, cols, ow, mask) if ow else None
        if r is None:
            break
        c, tb, outs = rebuild(c, tb, outs, {r[0]: r[1]})
    res = {"U": {}, "V": {}, "W": {}, "M": {}}
    for (kind, j), l in zip(keys, outs):
        res[kind][j] = l
    return c, tb, res["U"], res["V"], res["W"], res["M"]


_UNRANK = {}


def import_unrank3(c, tb, g):
    """Copy the pruned unranking block (build_unrank3_pruned(g)) into circuit c, with its t inputs connected to the
    literals tb.  Returns the one-hot literal dicts U, V, W inside c."""
    if g not in _UNRANK:
        _UNRANK[g] = build_unrank3_pruned(g)
    src, tin, U, V, Wd, Mb = _UNRANK[g]
    m = dict(zip(tin, tb))
    first = len(c.nodes)
    memo = {}

    def node(u):
        if u in memo:
            return memo[u]
        if u in m:
            r = m[u]
        else:
            nd = src.nodes[u]
            r = lg(c, nd[1], node(nd[2]), node(nd[3]))
        memo[u] = r
        return r

    def lit(l):
        if is_const(l):
            return l
        r = node(l[0])
        return r if l[1] else NEG(r)

    res = tuple({j: lit(l) for j, l in d.items()} for d in (U, V, Wd, Mb))
    c.unrank_block = set(range(first, len(c.nodes)))
    return res


# ----------------------------------------------------------------------------- tests
def _scan(c, cols, outputs, mask):
    """Single-gate scan over the given executions (bit-sliced columns): every reachable gate is replaced in turn by
    0, 1, a, ~a, b, ~b (a, b its inputs) and the outputs are re-evaluated (only the gate's descendants change);
    in addition each gate's value column is compared with the column of every other reachable non-descendant
    wire and its negation.
    Returns the gates for which some replacement leaves every output unchanged, or which equal another
    non-descendant wire or its negation, on every given execution.  When the
    executions are all valid executions this is the exact rules.md section 5 kind-3 test; on a subset of valid
    executions an empty result is still a certificate (each replacement is refuted by an explicit execution)."""
    _, val = evaluate_sliced(c, cols, outputs, mask)
    reach = c.reachable(outputs)
    cons = {v: [] for v in reach}
    for v in reach:
        nd = c.nodes[v]
        if nd[0] == "g":
            for u in nd[2:]:
                if u >= 0:
                    cons[u].append(v)
    outset = set(outputs)
    byval = {}
    for v in reach:
        byval.setdefault(val[v], []).append(v)
    removable = []
    for g in sorted(reach):
        nd = c.nodes[g]
        if nd[0] == "in":
            continue
        assert nd[0] == "g", "unexpected NOT gate"
        desc, st = set(), [g]
        while st:
            v = st.pop()
            for y in cons[v]:
                if y not in desc:
                    desc.add(y)
                    st.append(y)
        order = sorted(desc)
        watch = [o for o in outset if o == g or o in desc]
        a, b = nd[2], nd[3]
        ok = True
        for rep in (0, mask, val[a], ~val[a] & mask, val[b], ~val[b] & mask):
            new = {g: rep}
            for y in order:
                t, u, v = c.nodes[y][1:]
                new[y] = eval_table(t, new.get(u, val[u]), new.get(v, val[v]), mask)
            if all(new.get(o, val[o]) == val[o] for o in watch):
                ok = False
                break
        if not ok:
            removable.append(g)
            continue
        # stricter reviewer standard: the gate must not equal any other existing non-descendant wire (or its
        # negation) on the given executions -- otherwise rewiring its consumers to that wire would remove it
        for u in byval.get(val[g], []) + byval.get(~val[g] & mask, []):
            if u != g and u not in desc:
                removable.append(g)
                break
    return removable


def _prng(seed):
    s = seed
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield s >> 11


def coords(g, k, i):
    """index i -> (t, a, b, c) and the three variables (u, a), (v, b), (w, c) as positions p = j K + o."""
    K = 1 << k
    t, r = divmod(i, K ** 3)
    cc, r = divmod(r, K * K)
    b, a = divmod(r, K)
    u, v, w = triples(g)[t]
    return (u * K + a, v * K + b, w * K + cc)


def answer_direct(g, k, zbit, ones):
    """A[p] = d f / d z_p for the database with 1-positions `ones`; zbit(p) is the query bit.  Returns the set of
    positions with A[p] = 1."""
    A = {}
    for i in ones:
        pu, pv, pw = coords(g, k, i)
        for p, bit in ((pu, zbit(pv) & zbit(pw)), (pv, zbit(pu) & zbit(pw)), (pw, zbit(pu) & zbit(pv))):
            A[p] = A.get(p, 0) ^ bit
    return {p for p, bit in A.items() if bit}


def _cols_from_sets(sets, width):
    cols = [0] * width
    for e, st in enumerate(sets):
        for j in st:
            cols[j] |= 1 << e
    return cols


def _check_protocol(g, k, execs, scan_client=True, fast_scan_reconstruct=False):
    """execs: list of (i, z, ones).  Query circuit -> direct answers of both servers -> reconstruction circuit,
    bit-sliced over the executions; asserts q2 = z XOR v, v = indicator of the index's three variables, output
    x_i; optionally certifies the two client circuits with _scan."""
    K, T, n0, m = dims(g, k)
    E = len(execs)
    mask = (1 << E) - 1
    cq, idx, z, q2, v = build_query(g, k)
    qcols = dict(zip(idx, _cols_from_sets([[j for j in range(len(idx)) if (e[0] >> j) & 1] for e in execs], len(idx))))
    full = (1 << m) - 1
    ones_rows = sum(1 << t for t, e in enumerate(execs) if e[1] == full)
    other = _cols_from_sets([[j for j in range(m) if (e[1] >> j) & 1] if e[1] not in (0, full) else []
                             for e in execs], m)
    zcols = [ones_rows | oc for oc in other]
    qcols.update(zip(z, zcols))
    sw = [u for u, _ in v if not is_const((u, 1))]
    qouts = q2 + sw
    _, qval = evaluate_sliced(cq, qcols, qouts, mask)
    assert cq.size(qouts) == GQ(g, k)
    unit = [0] * m
    sets = []
    for t, e in enumerate(execs):
        S = coords(g, k, e[0])
        sets.append(S)
        for p in S:
            unit[p] |= 1 << t
    for p in range(m):
        assert qval[q2[p]] == zcols[p] ^ unit[p], ("q2", g, k, p)
        u, pol = v[p]
        assert (qval[u] if pol else ~qval[u] & mask) == unit[p], ("state", g, k, p)
    F1, F2 = [], []
    for t, (i, zz, ones) in enumerate(execs):
        S = set(sets[t])
        F1.append(answer_direct(g, k, lambda p: (zz >> p) & 1, ones))
        F2.append(answer_direct(g, k, lambda p: ((zz >> p) & 1) ^ (p in S), ones))
    cr, s, A1, A2, out = build_reconstruct(g, k, [pol for _, pol in v])
    assert cr.size([out]) == GR(g, k)
    rcols = {s[p]: qval[v[p][0]] for p in range(m)}
    rcols.update(zip(A1, _cols_from_sets(F1, m)))
    rcols.update(zip(A2, _cols_from_sets(F2, m)))
    (got,), _ = evaluate_sliced(cr, rcols, [out], mask)
    expect = sum(1 << t for t, (i, zz, ones) in enumerate(execs) if i in ones)
    assert got == expect, ("protocol output", g, k)
    if scan_client:
        assert not _scan(cq, qcols, qouts, mask), ("query circuit removable gate", g, k)
        assert not _scan(cr, rcols, [out], mask), ("reconstruction removable gate", g, k)
    if fast_scan_reconstruct:
        bad = find_removable(cr, rcols, [out], mask, collect=True)
        assert not bad, ("reconstruction removable gates", g, k, bad[:5])
    return E


def _witness_execs(g, k, index_list, gen, ncoins=3):
    """For each index i: coins 0, 1^m and `ncoins` pseudo-random strings; databases {}, {i}, {i with a, b or c
    changed by one (mod K)}, {the index with the same offsets and the next triple}, and {i, i'} (i' the first
    neighbour)."""
    K, T, n0, m = dims(g, k)
    ex = []
    for i in index_list:
        t, r = divmod(i, K ** 3)
        cc, r = divmod(r, K * K)
        b, a = divmod(r, K)
        base = t * K ** 3
        alt = [base + cc * K * K + b * K + (a + 1) % K, base + cc * K * K + ((b + 1) % K) * K + a,
               base + ((cc + 1) % K) * K * K + b * K + a, ((t + 1) % T) * K ** 3 + r + cc * K * K]
        dbs = [[], [i]] + [[u] for u in alt] + [[i, alt[0]]]
        zs = [0, (1 << m) - 1] + [next(gen) % (1 << m) for _ in range(ncoins)]
        for zz in zs:
            for d in dbs:
                ex.append((i, zz, d))
    return ex


UNRANK_CASES = list(range(3, 31))
EXHAUSTIVE = (3, 1)
WITNESS_CASES = [(4, 1), (5, 1), (6, 1), (4, 2), (5, 2), (7, 2), (9, 1), (6, 3)]


EXHAUSTIVE_QUERY_CASES = [(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (3, 2), (4, 2), (5, 2)]


def exhaustive_query(g, k):
    """Evaluate the built query circuit (build_query, the code that builds the listed circuits) on every valid
    index i < n0 and every coin string z in {0,1}^m, against the direct definition: state v = 1_{S_i} and
    q2 = z XOR v.  Executions are bit-sliced: index-major, coin-minor.  Returns the number of executions."""
    K, T, n0, m = dims(g, k)
    cq, idx, z, q2, v = build_query(g, k)
    M = 1 << m
    full = (1 << M) - 1
    zpat = []
    for p in range(m):
        per = 1 << (p + 1)
        unit = ((1 << (1 << p)) - 1) << (1 << p)
        zpat.append(unit * (full // ((1 << per) - 1)))
    chunk = max(1, (1 << 22) // M)
    outs = q2 + [u for u, _ in v]
    for i0 in range(0, n0, chunk):
        cnt = min(chunk, n0 - i0)
        E = cnt * M
        mask = (1 << E) - 1
        rep = mask // full
        cols = {z[p]: zpat[p] * rep for p in range(m)}
        for j, w_ in enumerate(idx):
            cols[w_] = sum(full << ((i - i0) * M) for i in range(i0, i0 + cnt) if (i >> j) & 1)
        unit = [0] * m
        for i in range(i0, i0 + cnt):
            for p in coords(g, k, i):
                unit[p] |= full << ((i - i0) * M)
        _, val = evaluate_sliced(cq, cols, outs, mask)
        for p in range(m):
            u, pol = v[p]
            assert (val[u] if pol else ~val[u] & mask) == unit[p], ("exhaustive state", g, k, p, i0)
            assert val[q2[p]] == cols[z[p]] ^ unit[p], ("exhaustive q2", g, k, p, i0)
    return n0 * M


def query_build_arcs(g, k):
    """The set of executed source arcs (function, previous line, line) of costs.py while build_query(g, k) builds
    the query circuit from scratch (caches cleared, so the unranking block is constructed and pruned again)."""
    import sys
    _UNRANK.clear()
    _TRIPLES.clear()
    fn = build_query.__code__.co_filename
    arcs, last = set(), {}

    def tr(frame, ev, arg):
        if frame.f_code.co_filename != fn:
            return None
        key = id(frame)
        if ev == "call":
            last[key] = -1
        elif ev == "line":
            arcs.add((frame.f_code.co_name, last.get(key, -1), frame.f_lineno))
            last[key] = frame.f_lineno
        elif ev == "return":
            arcs.add((frame.f_code.co_name, last.pop(key, -1), "return"))
        return tr

    sys.settrace(tr)
    try:
        build_query(g, k)
    finally:
        sys.settrace(None)
        _UNRANK.clear()
    return arcs


def listed_point_coverage_certificate():
    """Branch (arc) coverage: every source arc executed while building the listed query circuits is executed while
    building some EXHAUSTIVE_QUERY_CASES circuit, which small_case_test evaluates on every valid input."""
    small = set()
    for g, k in EXHAUSTIVE_QUERY_CASES:
        small |= query_build_arcs(g, k)
    out = []
    for g, k in PARAMS:
        arcs = query_build_arcs(g, k)
        miss = sorted(map(str, arcs - small))
        assert not miss, ("listed-point arcs not covered by exhaustive cases", g, k, miss[:10])
        out.append({"params": [g, k], "listed_arcs": len(arcs), "exhaustive_case_arcs": len(small),
                    "uncovered_arcs": 0})
    return out



def check_unrank(g, independent=True):
    """The pruned unranking block on every t < C(g, 3): exact one-hots, and (independent=True) the generic exact
    scan _scan (single-gate replacements and equality with other wires) finds nothing."""
    T = comb(g, 3)
    c, tb, U, V, Wd, Mb = build_unrank3_pruned(g)
    mask = (1 << T) - 1
    cols = {u: sum(1 << t for t in range(T) if (t >> j) & 1) for j, u in enumerate(tb)}
    outs = [l[0] for d in (U, V, Wd, Mb) for l in d.values() if not is_const(l)]
    _, val = evaluate_sliced(c, cols, outs, mask) if outs else (None, {})
    lv = lambda l: (mask if cval(l) else 0) if is_const(l) else (val[l[0]] if l[1] else ~val[l[0]] & mask)
    tr = triples(g)
    for d, pos in ((U, 0), (V, 1), (Wd, 2)):
        assert sorted(d) == list(range(pos, g - 2 + pos)), ("one-hot range", g, pos)
        for j, l in d.items():
            assert lv(l) == sum(1 << i for i, tp in enumerate(tr) if tp[pos] == j), ("unrank", g, pos, j)
    for j, l in Mb.items():
        assert lv(l) == sum(1 << i for i, tp in enumerate(tr) if j in tp), ("membership", g, j)
    if independent and outs:
        assert not _scan(c, cols, outs, mask), ("unrank removable gate", g)
    return c.size(outs)


def small_case_test():
    rep = {}
    rep["unrank_cases"] = [check_unrank(g) for g in UNRANK_CASES] and len(UNRANK_CASES)
    g, k = EXHAUSTIVE
    K, T, n0, m = dims(g, k)
    execs = [(i, zz, [u for u in range(n0) if (d >> u) & 1]) for d in range(1 << n0) for zz in range(1 << m)
             for i in range(n0)]
    rep["exhaustive_protocol_executions"] = _check_protocol(g, k, execs)
    # query circuit exhaustively over every valid index and every coin string (EXHAUSTIVE_QUERY_CASES)
    qex = 0
    for g, k in EXHAUSTIVE_QUERY_CASES:
        qex += exhaustive_query(g, k)
    rep["exhaustive_query_executions"] = qex
    gen = _prng(2027)
    wex = 0
    for p in WITNESS_CASES:
        K, T, n0, m = dims(*p)
        wex += _check_protocol(*p, _witness_execs(*p, range(n0), gen, ncoins=2 if n0 > 2000 else 3))
    rep["witness_cases"] = len(WITNESS_CASES)
    rep["witness_executions"] = wex
    cnt = 0
    for g in range(3, 12):
        for k in (1, 2, 3):
            K, T, n0, m = dims(g, k)
            cr, s, A1, A2, out = build_reconstruct(g, k, [1] * m)
            assert cr.size([out]) == GR(g, k)
            cnt += 1
    rep["closed_form_count_checks"] = cnt
    assert sorted({q[:2] for q in GP_PARAMS}) == PARAMS
    rep.update(gp_small_case_test())
    return rep


def listed_point_unrank_certificate():
    """At each listed point, the pruned unranking block on every valid t < C(g, 3): exact one-hot role literals and
    membership literals, and the independent exact scan _scan (single-gate replacements {0, 1, a, ~a, b, ~b} and
    equality with any other non-descendant wire or its negation) finds no removable gate."""
    return [{"params": [g, k], "valid_t": comb(g, 3), "unrank_gates": check_unrank(g), "removable_gates": 0}
            for g, k in PARAMS]


def _listed_indices(g, k):
    """Indices covering every (group, role, offset): for each group j and offset o, an index whose monomial uses
    variable (j, o) in each role (u, v, w) that j can take."""
    K = 1 << k
    rank = {tp: t for t, tp in enumerate(triples(g))}

    def index(tp, a, b, cc):
        return rank[tp] * K ** 3 + cc * K * K + b * K + a

    idx = set()
    for j in range(g):
        for o in range(K):
            if j <= g - 3:
                idx.add(index((j, j + 1, g - 1 if j + 1 < g - 1 else j + 2), o, (o + 1) % K, (o + 2) % K))
            if 1 <= j <= g - 2:
                idx.add(index((j - 1, j, g - 1), (o + 3) % K, o, (o + 1) % K))
            if j >= 2:
                idx.add(index((0, 1, j), (o + 7) % K, (o + 5) % K, o))
    return sorted(idx)


def listed_point_reconstruct_certificate():
    """At each listed point, the reconstruction circuit on valid executions built analytically: the state is the
    indicator v of the index's three variables (the value the query circuit outputs, checked by
    listed_point_client_certificate) and the answers are computed directly from the definition A[p] = df/dz_p.
    Indices: _listed_indices (every variable in every role); per index i with variables pu, pv, pw the executions
    (coins z, database {i}) for z in {0, 1^m, e_pu, e_pv}, and (coins 0, {i with a, b or c changed by one}).  Checks the output x_i and
    certifies every reconstruction gate with the exact event-driven scan."""
    out = []
    for g, k in PARAMS:
        K, T, n0, m = dims(g, k)
        execs = []
        for i in _listed_indices(g, k):
            tt, r = divmod(i, K ** 3)
            cc, r = divmod(r, K * K)
            b, a = divmod(r, K)
            base = tt * K ** 3
            alt = [base + cc * K * K + b * K + (a + 1) % K, base + cc * K * K + ((b + 1) % K) * K + a,
                   base + ((cc + 1) % K) * K * K + b * K + a]
            pu, pv, pw = coords(g, k, i)
            execs += [(i, zz, [i]) for zz in (0, (1 << m) - 1, 1 << pu, 1 << pv)] + [(i, 0, [u]) for u in alt]
        E = len(execs)
        mask = (1 << E) - 1
        cq, idx, z, q2, v = build_query(g, k)
        cr, s, A1, A2, outw = build_reconstruct(g, k, [pol for _, pol in v])
        assert cr.size([outw]) == GR(g, k)
        sets, F1, F2 = [], [], []
        for (i, zz, ones) in execs:
            S = set(coords(g, k, i))
            sets.append(S)
            F1.append(answer_direct(g, k, lambda p: (zz >> p) & 1, ones))
            F2.append(answer_direct(g, k, lambda p: ((zz >> p) & 1) ^ (p in S), ones))
        ind = _cols_from_sets(sets, m)
        rcols = {s[p]: (ind[p] if v[p][1] else ~ind[p] & mask) for p in range(m)}
        rcols.update(zip(A1, _cols_from_sets(F1, m)))
        rcols.update(zip(A2, _cols_from_sets(F2, m)))
        (got,), _ = evaluate_sliced(cr, rcols, [outw], mask)
        assert got == sum(1 << t for t, (i, zz, ones) in enumerate(execs) if i in ones), "reconstruction output"
        bad = find_removable(cr, rcols, [outw], mask, collect=True)
        assert not bad, ("reconstruction removable gates", bad[:5])
        out.append({"params": [g, k], "executions": E, "GR": GR(g, k), "removable_gates": 0})
    return out


def listed_point_client_certificate():
    """At each listed point, the query circuit on every (group, role, offset) combination (_listed_indices) with
    coins 0 and 1^m: q2 = z XOR v and the state v are checked, and every gate outside the unranking block (which
    is certified exhaustively by listed_point_unrank_certificate) is certified by the exact event-driven scan.
    "Certified" means: every replacement of the gate by 0, 1, an input, its negation, or another non-descendant
    wire (or its negation) is refuted by one of the executions."""
    out = []
    for g, k in PARAMS:
        K, T, n0, m = dims(g, k)
        idx_all = _listed_indices(g, k)
        cq, idx, z, q2, v = build_query(g, k)
        execs = [(i, zz) for i in sorted(idx_all) for zz in (0, (1 << m) - 1)]
        E = len(execs)
        mask = (1 << E) - 1
        cols = dict(zip(idx, _cols_from_sets([[j for j in range(len(idx)) if (e[0] >> j) & 1] for e in execs],
                                             len(idx))))
        ones = sum(1 << t for t, e in enumerate(execs) if e[1])
        cols.update({w: ones for w in z})
        qouts = q2 + [u for u, _ in v]
        _, val = evaluate_sliced(cq, cols, qouts, mask)
        for t, (i, zz) in enumerate(execs):
            S = set(coords(g, k, i))
            for p in range(m):
                assert (val[q2[p]] >> t) & 1 == ((zz >> p) & 1) ^ (p in S), ("q2", t, p)
        assert cq.size(qouts) == GQ(g, k)
        reach = cq.reachable(qouts)
        block = cq.unrank_block & reach
        bad_q = find_removable(cq, cols, qouts, mask, collect=True, skip=block)
        assert not bad_q, ("query circuit removable gates", bad_q[:5])
        out.append({"params": [g, k], "query_gates": cq.size(qouts), "unrank_block_gates": len(
            [u for u in block if cq.nodes[u][0] == "g"]), "indices": len(idx_all), "query_executions": E,
                    "removable_client_gates_outside_block": 0})
    return out




# ============================================================================= precomputed subset sums (server side)
def bsizes(K, G):
    """Balanced split of the K coordinates of a group into G consecutive blocks: the first K mod G blocks have
    ceil(K / G) coordinates, the others floor(K / G)."""
    q, r = divmod(K, G)
    return [q + 1] * r + [q] * (G - r)


def gp_ok(g, k, G):
    return params_ok(g, k) and 1 <= G <= (1 << k)


def gp_records(g, k):
    """Record membership.  Structure 1, record of group W (2 <= W < g): the triples (u, v, W) in colex order
    (ranks C(W, 3) .. C(W + 1, 3) - 1); triple with local index j occupies positions j K^2 + b K + a.
    Structure 2, record of group U (0 <= U <= g - 3): the triples (U, v, w) in colex order; local index j occupies
    positions j K^2 + c K + b.  Returns (rec1, rec2): dicts group -> list of triple ranks, and the inverse maps
    rank -> (W, j1), rank -> (U, j2)."""
    rec1, rec2, inv1, inv2 = {}, {}, {}, {}
    for t, (u, v, w) in enumerate(triples(g)):
        inv1[t] = (w, len(rec1.setdefault(w, [])))
        rec1[w].append(t)
        inv2[t] = (u, len(rec2.setdefault(u, [])))
        rec2[u].append(t)
    return rec1, rec2, inv1, inv2


def gp_layout(g, k, G, w=W):
    """Block layout (both servers identical).  Block 0 is the zero block.  The K coordinates of every variable group
    are split into the G blocks bsizes(K, G) (sizes s_h, first coordinate o_h).  For every record family and part
    there is a run of 2^{s_h} - 1 blocks; record T (1 <= T < 2^{s_h}) is block start + T - 1.  Structure 2 is
    stored first: for U = 0 .. g - 3, block h and part k < m2(U) = ceil(L2(U) / w), the run start2[U][h][k] holds
    bits [k w, (k+1) w) of Y2_{U,h,T}[j K^2 + c K + b] = XOR_{a in T} x[t_j, c, b, a] (L2(U) = C(g-1-U, 2) K^2).
    Structure 1 follows: for W = 2 .. g - 1, run start1[W][h][k] holds bits [k w, (k+1) w) of
    Y1_{W,h,T}[j K^2 + b K + a] = XOR_{c in T} x[t_j, c, b, a] (L1(W) = C(W, 2) K^2).  Runs are consecutive from
    block 1 in the order (structure 2, U, h, k), then (structure 1, W, h, k).  The stored length S stops at the last
    record bit (structure 1, W = g - 1, h = G - 1, T = 2^{s_h} - 1, part m1(g - 1) - 1), so every stored alignment
    gap is followed by a further record part."""
    K = 1 << k
    sz = bsizes(K, G)
    L1 = {Wg: comb(Wg, 2) * K * K for Wg in range(2, g)}
    L2 = {U: comb(g - 1 - U, 2) * K * K for U in range(g - 2)}
    m1 = {Wg: -(-L1[Wg] // w) for Wg in L1}
    m2 = {U: -(-L2[U] // w) for U in L2}
    off = 1
    start2 = {}
    for U in range(g - 2):
        start2[U] = []
        for s in sz:
            start2[U].append([off + kk * ((1 << s) - 1) for kk in range(m2[U])])
            off += m2[U] * ((1 << s) - 1)
    start1 = {}
    for Wg in range(2, g):
        start1[Wg] = []
        for s in sz:
            start1[Wg].append([off + kk * ((1 << s) - 1) for kk in range(m1[Wg])])
            off += m1[Wg] * ((1 << s) - 1)
    S = off * w - (m1[g - 1] * w - L1[g - 1])
    return dict(K=K, sz=sz, L1=L1, L2=L2, m1=m1, m2=m2, start1=start1, start2=start2, blocks=off, S=S)


def build_store_gp(g, k, G, w=W):
    """Preprocessing circuit: inputs x (n0 wires, x[t K^3 + c K^2 + b K + a]); outputs the S stored bits (ZERO for
    the zero block and the alignment gaps).  Within each coordinate block, the record of T with |T| >= 2 is the
    record of T minus its top element XOR one database bit per position (one XOR gate)."""
    K, T_, n0, m = dims(g, k)
    Lo = gp_layout(g, k, G, w)
    rec1, rec2, _, _ = gp_records(g, k)
    c = Circuit()
    x = [c.input() for _ in range(n0)]
    ds = [ZERO] * Lo["S"]
    KK = K * K

    def X(t, cc, b, a):
        return x[t * K ** 3 + cc * KK + b * K + a]

    for fam, recs, start, Lr in ((2, rec2, Lo["start2"], Lo["L2"]), (1, rec1, Lo["start1"], Lo["L1"])):
        for key in sorted(recs):
            tl = recs[key]
            o = 0
            for h, s in enumerate(Lo["sz"]):
                rec = {0: [ZERO] * Lr[key]}
                for T in range(1, 1 << s):
                    jb = T.bit_length() - 1
                    co = o + jb
                    row = []
                    for p in range(Lr[key]):
                        j, r = divmod(p, KK)
                        hi, lo = divmod(r, K)
                        # structure 1: p = j K^2 + b K + a (co = c);  structure 2: p = j K^2 + c K + b (co = a)
                        xb = X(tl[j], co, hi, lo) if fam == 1 else X(tl[j], hi, lo, co)
                        row.append(c.XOR(rec[T ^ (1 << jb)][p], xb))
                    rec[T] = row
                    for p in range(Lr[key]):
                        kk, r = divmod(p, w)
                        ds[(start[key][h][kk] + T - 1) * w + r] = row[p]
                o += s
    return c, x, ds



# ----------------------------------------------------------------------------- computed read addresses
def run_params(s, tg):
    """For a run of size tg >= 2 starting at block s >= 1: s - 1 = 2^tg a + b (0 <= b < 2^tg),
    h0 = a + [b > 0], K = bitlength(h0), h = 2^K + h0, base = s - 1 - 2^tg h, and the T = 0 offset
    v = 2^tg h - (s - 1) = 2^(tg + K) + (2^tg - b if b else 0)."""
    a, b = divmod(s - 1, 1 << tg)
    h0 = a + (1 if b else 0)
    K = h0.bit_length()
    h = (1 << K) + h0
    v = (1 << tg) * h - (s - 1)
    return dict(a=a, b=b, h0=h0, K=K, h=h, v=v, base=s - 1 - (1 << tg) * h)


def build_addr_run(c, T, s):
    """Read address of one record part run (records T = 1 .. 2^tg - 1 at blocks s .. s + 2^tg - 2; the zero block
    is block 0) from the group's query bits T (wires, bit j <-> position j of the group).
    tg = 1: base 0, offset = T_0 * s (the wire T_0 at the 1-positions of s; no gates).
    tg >= 2: base = s - 1 - 2^tg h, offset = 2^tg h + T if T != 0 and v if T = 0 (run_params), built with
      nz = T_0 OR ... OR T_{tg-1} (a chain of tg - 1 ORs, shared by all runs of the group: identical gates merge):
      bit j < tg: T_j if bit_j(v) = 0, else the gate T_j OR NOT nz (shared within the group);
      bit j >= tg: bit_j(2^tg h) = bit_{j-tg}(h) and bit_j(v) are constants with v's high part 2^K a submask of h:
      equal -> that constant; (1, 0) -> nz.  No NOT gate is needed.
    Returns (base, offset wires, least significant first)."""
    tg = len(T)
    if tg == 1:
        return 0, [T[0] if (s >> j) & 1 else ZERO for j in range(s.bit_length())]
    P = run_params(s, tg)
    h, v = P["h"], P["v"]
    hv = (1 << tg) * h
    width = (hv + (1 << tg) - 1).bit_length()
    nzw = [None]

    def nz():
        if nzw[0] is None:
            u = T[0]
            for j in range(1, tg):
                u = c.OR(u, T[j])
            nzw[0] = u
        return nzw[0]

    off = []
    for j in range(width):
        if j < tg:
            off.append(c.gate(0b1101, T[j], nz()) if (v >> j) & 1 else T[j])      # T_j OR NOT nz
        else:
            hi, lo = (hv >> j) & 1, (v >> j) & 1
            assert not (lo and not hi)
            off.append((ONE if hi else ZERO) if hi == lo else nz())
    return P["base"], off


def group_addr_count(starts, tg):
    """Address gates of one group whose runs start at the blocks `starts` (closed form of build_addr_run with
    merging): 0 if tg = 1; otherwise |J| + (tg - 1) [J nonempty or some h0 != 0], where J is the set of low
    positions j < tg with bit_j(v) = 1 for some run of the group."""
    if tg == 1:
        return 0
    J, need = set(), False
    for s in starts:
        P = run_params(s, tg)
        J |= {j for j in range(tg) if (P["v"] >> j) & 1}
        need = need or P["h0"] != 0
    return len(J) + ((tg - 1) if (J or need) else 0)



def build_answer_gp(g, k, G, w=W):
    """Answer circuit: inputs the query z' (m wires) and the read outputs.  Reads: for every record (W of
    structure 1, U of structure 2), coordinate block h and part k, one read whose address (build_addr_run on the
    s_h query wires z'[W K + o_h ..], resp. z'[U K + o_h ..]) is start + T - 1 if those bits T are non-zero and 0
    (the zero block) if T = 0.
    Per triple t = (u, v, w):  Q[b][a] = XOR_h read1(w, h)[j1 K^2 + b K + a] = XOR_c z'_{w,c} x[t, c, b, a],
    Z[c][b] = XOR_h read2(u, h)[j2 K^2 + c K + b] = XOR_a z'_{u,a} x[t, c, b, a];
    A[u K + a] ^= z'_{v,b} Q[b][a],  A[v K + b] ^= z'_{u,a} Q[b][a],  A[w K + c] ^= z'_{v,b} Z[c][b].
    Returns (circuit, z wires, reads, outputs A, address wires); reads = list of (base, offset wires, w output
    wires, (run start, T wires))."""
    K, T_, n0, m = dims(g, k)
    Lo = gp_layout(g, k, G, w)
    rec1, rec2, inv1, inv2 = gp_records(g, k)
    c = Circuit()
    z = [c.input() for _ in range(m)]
    reads, awires = [], []
    RD = {}
    for fam, recs, start, mm in ((2, rec2, Lo["start2"], Lo["m2"]), (1, rec1, Lo["start1"], Lo["m1"])):
        for key in sorted(recs):
            o = 0
            for h, s in enumerate(Lo["sz"]):
                Tw = z[key * K + o:key * K + o + s]
                for kk in range(mm[key]):
                    base, off = build_addr_run(c, Tw, start[key][h][kk])
                    outs = [c.input() for _ in range(w)]
                    reads.append((base, off, outs, (start[key][h][kk], Tw)))
                    awires += [u for u in off if u >= 0]
                    RD[(fam, key, h, kk)] = outs
                o += s
    acc = [None] * m

    def add(p, term):
        acc[p] = term if acc[p] is None else c.XOR(acc[p], term)

    def fold(fam, key, p):
        kk, r = divmod(p, w)
        s = None
        for h in range(G):
            u_ = RD[(fam, key, h, kk)][r]
            s = u_ if s is None else c.XOR(s, u_)
        return s

    KK = K * K
    for t, (u, v, wg) in enumerate(triples(g)):
        _, j1 = inv1[t]
        _, j2 = inv2[t]
        Q = [[fold(1, wg, j1 * KK + b * K + a) for a in range(K)] for b in range(K)]
        Z = [[fold(2, u, j2 * KK + cc * K + b) for b in range(K)] for cc in range(K)]
        for a in range(K):
            for b in range(K):
                add(u * K + a, c.AND(z[v * K + b], Q[b][a]))
        for b in range(K):
            for a in range(K):
                add(v * K + b, c.AND(z[u * K + a], Q[b][a]))
        for cc in range(K):
            for b in range(K):
                add(wg * K + cc, c.AND(z[v * K + b], Z[cc][b]))
    return c, z, reads, acc, awires


def gp_addr_groups(g, k, G, w=W):
    """The address groups: one per (variable group V, coordinate block h), holding the run starts of every read
    whose offset is built on the query wires z'[V K + o_h ..]: the runs of structure 1 with W = V (2 <= V <= g - 1)
    and of structure 2 with U = V (0 <= V <= g - 3).  The builder merges identical gates on the same wires, so the
    address gates of both structures' runs on one (V, h) are shared.  Returns [((V, h), size s_h, [starts])]."""
    Lo = gp_layout(g, k, G, w)
    out = []
    for V in range(g):
        for h, s in enumerate(Lo["sz"]):
            starts = (Lo["start2"][V][h] if V in Lo["start2"] else []) + (Lo["start1"][V][h] if V in Lo["start1"] else [])
            out.append(((V, h), s, starts))
    return out


def gp_addr_total(g, k, G, w=W):
    """Address gates A: the sum of group_addr_count over the address groups (gp_addr_groups)."""
    return sum(group_addr_count(starts, s) for _, s, starts in gp_addr_groups(g, k, G, w))


def gp_counts(g, k, G, w=W):
    """Exact expressions (per server): S, R = B, U (worst cases), G_A, G_P."""
    K, T_, n0, m = dims(g, k)
    sz = bsizes(K, G)
    m1 = {Wg: -(-comb(Wg, 2) * K * K // w) for Wg in range(2, g)}
    m2 = {U: -(-comb(g - 1 - U, 2) * K * K // w) for U in range(g - 2)}
    M = sum(m1.values()) + sum(m2.values())
    Sig = sum((1 << s) - 1 for s in sz)
    Pi = sum((1 << s) - s - 1 for s in sz)
    S = w * (1 + Sig * M) - (w * m1[g - 1] - comb(g - 1, 2) * K * K)
    return dict(S=S, R=G * M, B=G * M, U=2 * G * T_ * K * K,
                GA=T_ * K * K * (2 * G + 4) - m + gp_addr_total(g, k, G, w), GP=2 * Pi * T_ * K * K)


def gp_point(g, k, G, w=W):
    assert gp_ok(g, k, G) and comb(g - 1, 2) * (1 << (2 * k)) >= w    # theorem range (listed points)
    K, T_, n0, m = dims(g, k)
    srv = dict(gp_counts(g, k, G, w), Cq=m, Ca=m)
    return dict(family="group-triple-precomputed-zero", params=dict(g=g, k=k, G=G), n0=n0,
                servers=[dict(srv), dict(srv)], GQ=GQ(g, k), GR=GR(g, k), kc="perfect", kp="perfect")


GP_PARAMS = [(58, 5, G) for G in (32, 16, 11)]


def gp_id(pt):
    pr = pt["params"]
    return "gtpz_g%d_k%d_G%d" % (pr["g"], pr["k"], pr["G"])


# ----------------------------------------------------------------------------- tests of the precomputed server side
def _fast_cols(sets, width):
    """Bit-sliced columns: column j has bit e set iff j is in sets[e] (linear time via byte arrays)."""
    E = len(sets)
    nb = (E + 7) // 8
    arr = [bytearray(nb) for _ in range(width)]
    for e, st in enumerate(sets):
        byte, bit = e >> 3, 1 << (e & 7)
        for j in st:
            arr[j][byte] |= bit
    return [int.from_bytes(a, "little") for a in arr]


def _bits(v, n):
    return [j for j in range(n) if (v >> j) & 1]


def gp_check_addresses(g, k, G, w, ac, reads):
    """Every read's offset subcircuit inside the built answer circuit on every value of its group's query bits T
    (bit-sliced over 2^max(s) lanes): address = base + offset equals 0 for T = 0 and start + T - 1 otherwise, inside
    [0, ceil(S / w)); the non-zero address ranges [start, start + 2^s - 2] of the runs are pairwise disjoint and
    start at block 1.  Returns {read index: [address for T = 0, 1, ..]}."""
    Lo = gp_layout(g, k, G, w)
    nblk = -(-Lo["S"] // w)
    smax = max(Lo["sz"])
    E = 1 << smax
    mask = (1 << E) - 1
    cols = {v: 0 for v, nd in enumerate(ac.nodes) if nd[0] == "in"}
    for base, off, outs, (start, Tw) in reads:
        tg = len(Tw)
        for j, u in enumerate(Tw):
            cols[u] = sum(1 << v for v in range(E) if ((v % (1 << tg)) >> j) & 1)
    _, val = evaluate_sliced(ac, cols, [], mask)
    table, rng = {}, []
    for r, (base, off, outs, (start, Tw)) in enumerate(reads):
        tg = len(Tw)
        addrs = []
        for T in range(1 << tg):
            o = sum(((1 if u == ONE else 0 if u == ZERO else (val[u] >> T) & 1) << j) for j, u in enumerate(off))
            a_ = base + o
            assert a_ == (0 if T == 0 else start + T - 1) and 0 <= a_ < nblk, ("address", r, T, a_)
            addrs.append(a_)
        table[r] = addrs
        rng.append((start, start + (1 << tg) - 2))
    rng.sort()
    assert rng[0][0] >= 1 and all(rng[i][1] < rng[i + 1][0] for i in range(len(rng) - 1)), "ranges"
    return table


def gp_addr_group_test(g, k, G, w=W):
    """Each address group's subcircuit (gp_addr_groups: one per (variable group, coordinate block), with the runs
    of both structures on those query wires), built with all its runs so that shared gates merge, on every T: addresses, gate count group_addr_count, no NOT node, and the exact single-gate scan
    _scan with the offset bits as outputs.  Returns the number of (group, T) evaluations."""
    n = 0
    for key, tg, starts in gp_addr_groups(g, k, G, w):
        c = Circuit()
        T = [c.input() for _ in range(tg)]
        outs, offs = [], []
        for s in starts:
            base, off = build_addr_run(c, T, s)
            offs.append((s, base, off))
            outs += [u for u in off if u >= 0]
        outs = sorted(set(outs))
        assert c.size(outs) == group_addr_count(starts, tg), ("group addr count", key)
        assert all(nd[0] != "not" for nd in c.nodes), "NOT gate"
        E = 1 << tg
        mask = (1 << E) - 1
        cols = {u: sum(1 << v for v in range(E) if (v >> j) & 1) for j, u in enumerate(T)}
        _, val = evaluate_sliced(c, cols, outs, mask)
        for s, base, off in offs:
            for v in range(E):
                o = sum(((1 if u == ONE else 0 if u == ZERO else (val[u] >> v) & 1) << j) for j, u in enumerate(off))
                assert base + o == (0 if v == 0 else s + v - 1), ("group addr", key, s, v)
        if any(c.nodes[u][0] == "g" for u in c.reachable(outs)):
            assert not _scan(c, cols, outs, mask), ("addr removable", key)
        n += E
    return n


def _gp_answer_check(g, k, G, w, samples, scan=True):
    """samples: list of (z, db) integers (z an m-bit query, db an n0-bit database).  Preprocess db with the built
    store circuit, perform the reads at the addresses computed by the answer circuit's own address subcircuits
    (gp_check_addresses: exact on every value of the group's bits), evaluate the built answer circuit and compare
    with the direct answer (answer_direct).  S, R, G_A (with the address gates), G_P equal the exact expressions;
    optional exact scans (_scan) of the answer circuit and of the store circuit over the given executions (an empty
    result refutes every replacement and every equality with another non-descendant wire or its negation by an
    explicit execution)."""
    K, T_, n0, m = dims(g, k)
    cnt = gp_counts(g, k, G, w)
    sc, sx, ds = build_store_gp(g, k, G, w)
    assert len(ds) == cnt["S"] and ds[-1] >= 0, "S"          # the store ends at a record bit (a gate or wire)
    souts = [u for u in ds if u >= 0]
    assert sc.size(souts) == cnt["GP"], "GP"
    ca, zw, reads, F, aw = build_answer_gp(g, k, G, w)
    assert len(reads) == cnt["R"], "R"
    assert ca.size(F + aw) == cnt["GA"], ("GA", ca.size(F + aw), cnt["GA"])
    _check_U(ca, F, reads, cnt, w)
    table = gp_check_addresses(g, k, G, w, ca, reads)
    E = len(samples)
    mask = (1 << E) - 1
    zcols = _fast_cols([_bits(s_[0], m) for s_ in samples], m)
    xcols = _fast_cols([_bits(s_[1], n0) for s_ in samples], n0)
    _, sval = evaluate_sliced(sc, dict(zip(sx, xcols)), [], mask)
    dsv = [sval[u] if u >= 0 else 0 for u in ds]
    cols = dict(zip(zw, zcols))
    # bit-sliced reads: for each value T of the group's bits, the executions with that T read block table[r][T]
    for r, (base, offw, outs, (start, Tw)) in enumerate(reads):
        bitcols = [cols[u] for u in Tw]
        acc = [0] * w
        for T in range(1 << len(Tw)):
            sel = mask
            for j, bc in enumerate(bitcols):
                sel &= bc if (T >> j) & 1 else ~bc & mask
            if not sel:
                continue
            b0 = table[r][T] * w
            for q in range(w):
                if b0 + q < len(dsv):
                    acc[q] |= sel & dsv[b0 + q]
        for u, col in zip(outs, acc):
            cols[u] = col
    outs, _ = evaluate_sliced(ca, cols, F, mask)
    want = _fast_cols([answer_direct(g, k, lambda p, zz=zz: (zz >> p) & 1, _bits(db, n0)) for zz, db in samples], m)
    assert outs == want, ("gp answer", g, k, G, w)
    if scan:
        assert not _scan(ca, cols, F, mask), ("gp answer removable gate", g, k, G, w)
        assert not _scan(sc, dict(zip(sx, xcols)), souts, mask), ("gp store removable gate", g, k, G, w)
    return E


def _check_U(ca, F, reads, cnt, w):
    """U and B: the read output wires that feed a gate reachable from the outputs (or are outputs) number exactly
    U = 2 G T K^2 (the worst case: on executions where every group's bits are non-zero all addresses are
    distinct, so these positions are distinct), and B = R (the same executions; checked by the callers via
    gp_check_addresses)."""
    reach = ca.reachable(F)
    used = set()
    for v in reach:
        nd = ca.nodes[v]
        if nd[0] == "g":
            used.update((nd[2], nd[3]))
    used.update(F)
    rw = {u for base, offw, outs, _ in reads for u in outs}
    assert len(used & rw) == cnt["U"], ("U", len(used & rw), cnt["U"])
    assert cnt["B"] == cnt["R"] == len(reads)


GP_EXHAUSTIVE = [(3, 1, 2, 2), (3, 1, 1, 2)]
# For a fixed query the stored records, the reads and the answer are linear in x over F2, so every query against the
# zero database and every unit database certifies the answer on every database.
GP_LINEAR = [(3, 1, 1, 2), (4, 1, 2, 2), (4, 1, 1, 8), (5, 1, 2, 4), (3, 2, 2, 4), (3, 2, 3, 8), (3, 2, 4, 2),
             (4, 1, 2, 16), (5, 1, 1, 2)]
GP_SAMPLE = [(4, 2, 2, 16), (4, 2, 3, 8), (5, 2, 2, 32), (6, 1, 2, 8), (4, 3, 3, 64), (5, 2, 4, 16), (7, 1, 2, 4),
             (4, 3, 8, 8), (6, 2, 4, 4)]
GP_ADDR_CASES = [(9, 2, 1, 8), (9, 2, 2, 8), (8, 3, 3, 16), (8, 3, 2, 4), (7, 3, 1, 4)]


def gp_small_case_test():
    rep = {}
    ex0 = 0
    for g, k, G, w in GP_EXHAUSTIVE:
        K, T_, n0, m = dims(g, k)
        ex0 += _gp_answer_check(g, k, G, w, [(zz, d) for d in range(1 << n0) for zz in range(1 << m)])
    rep["gp_exhaustive_answer_executions"] = ex0
    lex = 0
    for p in GP_LINEAR:
        K, T_, n0, m = dims(*p[:2])
        lex += _gp_answer_check(*p, [(zz, d) for d in [0] + [1 << u for u in range(n0)] for zz in range(1 << m)])
    rep["gp_linear_cases"] = len(GP_LINEAR)
    rep["gp_linear_exhaustive_executions"] = lex
    gen = _prng(5151)
    sex = 0
    for p in GP_SAMPLE:
        K, T_, n0, m = dims(*p[:2])
        smp = [(0, 0), ((1 << m) - 1, (1 << n0) - 1)]
        smp += [(next(gen) % (1 << m), sum((next(gen) & 1) << u for u in range(n0))) for _ in range(160)]
        smp += [(next(gen) % (1 << m), 1 << u) for u in range(n0)]
        smp += [((1 << m) - 1 - (1 << j), next(gen) % (1 << n0)) for j in range(m)]
        smp += [(1 << j, next(gen) % (1 << n0)) for j in range(m)]
        sex += _gp_answer_check(*p, smp)
    rep["gp_sample_cases"] = len(GP_SAMPLE)
    rep["gp_sample_executions"] = sex
    cnt = 0
    for g in range(3, 8):
        for k in (1, 2):
            for G in range(1, (1 << k) + 1):
                for w in (2, 4, 8, 16, 64):
                    if not gp_ok(g, k, G) or dims(g, k)[2] > 2000:
                        continue
                    cn = gp_counts(g, k, G, w)
                    sc, sx, ds = build_store_gp(g, k, G, w)
                    assert len(ds) == cn["S"] and sc.size([u for u in ds if u >= 0]) == cn["GP"]
                    ca, _, reads, F, aw = build_answer_gp(g, k, G, w)
                    assert ca.size(F + aw) == cn["GA"] and len(reads) == cn["R"]
                    gp_check_addresses(g, k, G, w, ca, reads)
                    _check_U(ca, F, reads, cn, w)
                    assert ds[-1] >= 0 and len(ds) == gp_layout(g, k, G, w)["S"]
                    cnt += 1
    rep["gp_closed_form_checks"] = cnt
    rep["gp_addr_group_evaluations"] = sum(gp_addr_group_test(*p) for p in GP_ADDR_CASES)
    for p in GP_PARAMS:
        assert gp_ok(*p)
    return rep
def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "listed_point_certificate":
        print(json.dumps({"mode": mode, "passed": True, "coverage": listed_point_coverage_certificate(),
                          "addresses": [{"params": list(q), "address_group_evaluations": gp_addr_group_test(*q),
                                         "address_gates": gp_addr_total(*q), "removable_address_gates": 0}
                                        for q in GP_PARAMS],
                          "unranking": listed_point_unrank_certificate(),
                          "query": listed_point_client_certificate(),
                          "reconstruction": listed_point_reconstruct_certificate()}))
    elif mode == "size":
        out = []
        for pt in native_points():
            s1, s2 = pt["servers"]
            out.append({
                "id": gp_id(pt),
                "n0": str(pt["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(pt["GQ"]), "gr": str(pt["GR"]), "kc": "p", "kp": "p",
            })
        print(json.dumps({"mode": "size", "k": int(req.get("k", 9)), "count": len(out), "pts": out}))
    else:
        raise ValueError("unknown mode: %r" % mode)


if __name__ == "__main__":
    _yukon_entrypoint()
