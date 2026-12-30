"""Cost script: the two-server cube scheme (CGKS 3-dimensional cube, each server simulating four of eight servers).

rules.md revision 6.4.  Standard library only, exact integers, deterministic.

Parameters: integers k1, k2 >= 1 and K3 >= 2;  K1 = 2^k1,  K2 = 2^k2,  k3 = ceil(log2 K3)  (so 2^(k3-1) < K3 <= 2^k3),
    n0 = K1 * K2 * K3.  Index i < n0 is split by wiring as i = c*K1*K2 + b*K1 + a  (a < K1, b < K2, c < K3).

Per server (both identical, w = 32768):
    S = n0,  R = B = ceil(n0 / w),  U = n0,  G_P = 0,
    G_A = 4 K1 K2 K3 + 4 K1 K2 - K1 - K2 - K3,
    C_q = C_a = K1 + K2 + K3.
Client:
    G_Q = Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3
    G_R = 3 (K1 + K2 + K3) - 1
    RDec(1, 2) = 0;  for k >= 2 and 2^(k-1) < K <= 2^k, with lo = ceil(k/2), hi = k - lo:
        RDec(k, K) = K + RDec(lo, 2^lo) + RDec(hi, ceil(K / 2^lo));   Dec(k) = RDec(k, 2^k).
Errors: perfect correctness, perfect privacy.

All three gate counts are closed forms.  build_query / build_answer / build_reconstruct construct the circuits gate
by gate (folding/merging builder with the semantics of checkers/reference_circuits.py) and small_case_test() checks
at small parameters: exact gate counts against the closed forms; the whole protocol (query, both answers,
reconstruction) on every index, every coin string and every database (exhaustive cases) or on structured and
pseudo-random inputs (larger cases); and the single-gate replacements {0, 1, a, ~a, b, ~b} of rules.md section 5
kind 3 for every gate of every circuit over all valid executions of the exhaustive cases.
"""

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



# ----------------------------------------------------------------------------- literals and decoders
def lit_and(c, p, q):
    """[p true] AND [q true] for signed literals p = (wire, pol), q = (wire, pol): one gate (polarities absorbed)."""
    (u, pu), (v, pv) = p, q
    return c.gate(1 << (2 * pu + pv), u, v)


def lit_and_wire(c, p, v):
    """[p true] AND v: one gate."""
    u, pu = p
    return c.gate(1 << (2 * pu + 1), u, v)


def xor_lit(c, z, p):
    """z XOR [p true]: one gate (XOR if p is positive, XNOR if negative)."""
    u, pu = p
    return c.gate(0b0110 if pu else 0b1001, z, u)


def build_rdecoder(c, bits, K):
    """Minterm literals [bits = v] for v = 0 .. K-1, where k = len(bits) >= 1 and 2^(k-1) < K <= 2^k.

    k = 1 (then K = 2): the literals NOT x (v = 0) and x (v = 1), no gate.  k >= 2: lo = ceil(k/2) low bits and
    hi = k - lo high bits; build the full lo-decoder (2^lo values) and the hi-decoder for ceil(K / 2^lo) values,
    and emit one gate lit_and(lo(v mod 2^lo), hi(v >> lo)) for each v < K.
    """
    k = len(bits)
    assert k >= 1 and (1 << (k - 1)) < K <= (1 << k)
    if k == 1:
        return [(bits[0], 0), (bits[0], 1)]
    lo = (k + 1) // 2
    L = build_rdecoder(c, bits[:lo], 1 << lo)
    H = build_rdecoder(c, bits[lo:], -(-K // (1 << lo)))
    return [(lit_and(c, L[v & ((1 << lo) - 1)], H[v >> lo]), 1) for v in range(K)]


def RDec(k, K):
    if k == 1:
        return 0
    lo = (k + 1) // 2
    return K + RDec(lo, 1 << lo) + RDec(k - lo, -(-K // (1 << lo)))


def Dec(k):
    return RDec(k, 1 << k)


# ----------------------------------------------------------------------------- parameters
def dims(k1, k2, K3):
    K1, K2 = 1 << k1, 1 << k2
    k3 = (K3 - 1).bit_length()
    return K1, K2, K3, k3


def admissible(k, K):
    """(k, K) admissible: k = 1 and K = 2; or k >= 2, 2^(k-1) < K <= 2^k, and with lo = ceil(k/2), hi = k - lo,
    Khi = ceil(K / 2^lo), rho = K - (Khi - 1) 2^lo:  rho >= 2,  (rho = 2^lo or Khi >= 3),  admissible(hi, Khi).
    Every K = 2^k is admissible.  (These conditions exclude restricted-range removable decoder gates.)"""
    if k == 1:
        return K == 2
    if not ((1 << (k - 1)) < K <= (1 << k)):
        return False
    lo = (k + 1) // 2
    Khi = -(-K // (1 << lo))
    rho = K - (Khi - 1) * (1 << lo)
    return rho >= 2 and (rho == (1 << lo) or Khi >= 3) and admissible(k - lo, Khi)


def params_ok(k1, k2, K3):
    return k1 >= 1 and k2 >= 1 and K3 >= 2 and admissible((K3 - 1).bit_length(), K3)


# ----------------------------------------------------------------------------- the three circuits
def build_query(k1, k2, K3):
    """Inputs: index bits (k1 + k2 + k3, LSB first), coins alpha (K1), beta (K2), gamma (K3).
    Outputs: q1 = (alpha, beta, gamma) (wiring), q2 = (alpha ^ e_a, beta ^ e_b, gamma ^ e_c), and the client state:
    the minterm literals LA[a'] = [a = a'], LB[b'] = [b = b'], LC[c'] = [c = c']."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    c = Circuit()
    idx = [c.input() for _ in range(k1 + k2 + k3)]
    alpha = [c.input() for _ in range(K1)]
    beta = [c.input() for _ in range(K2)]
    gamma = [c.input() for _ in range(K3)]
    LA = build_rdecoder(c, idx[:k1], K1)
    LB = build_rdecoder(c, idx[k1:k1 + k2], K2)
    LC = build_rdecoder(c, idx[k1 + k2:], K3)
    q2 = [xor_lit(c, z, p) for z, p in zip(alpha, LA)] + [xor_lit(c, z, p) for z, p in zip(beta, LB)] + \
         [xor_lit(c, z, p) for z, p in zip(gamma, LC)]
    q1 = alpha + beta + gamma
    return c, idx, (alpha, beta, gamma), q1, q2, (LA, LB, LC)


def build_answer(k1, k2, K3):
    """Inputs: query (alpha, beta, gamma) and the stored bits x[i], i = c*K1*K2 + b*K1 + a (n0 wires, read outputs).
    Outputs: FA[a] = XOR_{b,c} beta_b gamma_c x[c,b,a];  FB[b] = XOR_{a,c} alpha_a gamma_c x[c,b,a];
             FC[c] = XOR_{a,b} alpha_a beta_b x[c,b,a]."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    c = Circuit()
    alpha = [c.input() for _ in range(K1)]
    beta = [c.input() for _ in range(K2)]
    gamma = [c.input() for _ in range(K3)]
    x = [c.input() for _ in range(K1 * K2 * K3)]
    X = lambda cc, b, a: x[cc * K1 * K2 + b * K1 + a]

    def xor_chain(terms):
        acc = terms[0]
        for t in terms[1:]:
            acc = c.XOR(acc, t)
        return acc

    Q = [[xor_chain([c.AND(gamma[cc], X(cc, b, a)) for cc in range(K3)]) for a in range(K1)] for b in range(K2)]
    FB = [xor_chain([c.AND(alpha[a], Q[b][a]) for a in range(K1)]) for b in range(K2)]
    FA = [xor_chain([c.AND(beta[b], Q[b][a]) for b in range(K2)]) for a in range(K1)]
    mu = [[c.AND(alpha[a], beta[b]) for a in range(K1)] for b in range(K2)]
    FC = [xor_chain([c.AND(mu[b][a], X(cc, b, a)) for b in range(K2) for a in range(K1)]) for cc in range(K3)]
    return c, (alpha, beta, gamma), x, FA + FB + FC


def build_reconstruct(k1, k2, K3):
    """Inputs: the state (for each coordinate with k >= 2 its K minterm wires; for k = 1 the single index bit, used
    through the literals NOT x / x) and the two answers F1, F2 (K1 + K2 + K3 wires each).
    Output: OR_a (LA[a] AND (F1A[a] ^ F2A[a]))  ^  (same for B)  ^  (same for C), each OR a balanced tree."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    c = Circuit()
    state_inputs, lits = [], []
    for k, K in ((k1, K1), (k2, K2), (k3, K3)):
        if k == 1:
            u = c.input()
            state_inputs.append([u])
            lits.append([(u, 0), (u, 1)])
        else:
            ws = [c.input() for _ in range(K)]
            state_inputs.append(ws)
            lits.append([(u, 1) for u in ws])
    tot = K1 + K2 + K3
    F1 = [c.input() for _ in range(tot)]
    F2 = [c.input() for _ in range(tot)]
    sels, off = [], 0
    for K, L in zip((K1, K2, K3), lits):
        terms = [lit_and_wire(c, L[v], c.XOR(F1[off + v], F2[off + v])) for v in range(K)]
        while len(terms) > 1:                 # balanced OR tree: K - 1 OR gates
            nxt = [c.OR(terms[t], terms[t + 1]) for t in range(0, len(terms) - 1, 2)]
            if len(terms) % 2:
                nxt.append(terms[-1])
            terms = nxt
        sels.append(terms[0])
        off += K
    out = c.XOR(c.XOR(sels[0], sels[1]), sels[2])
    return c, state_inputs, F1, F2, out


# ----------------------------------------------------------------------------- closed forms and the point
def GA(K1, K2, K3):
    return 4 * K1 * K2 * K3 + 4 * K1 * K2 - K1 - K2 - K3


def GQ(k1, k2, K3):
    K1, K2, K3, k3 = dims(k1, k2, K3)
    return Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3


def GR(K1, K2, K3):
    return 3 * (K1 + K2 + K3) - 1


def point(k1, k2, K3):
    assert params_ok(k1, k2, K3)
    K1, K2, K3, k3 = dims(k1, k2, K3)
    n0 = K1 * K2 * K3
    R = -(-n0 // W)
    srv = dict(S=n0, R=R, B=R, U=n0, GA=GA(K1, K2, K3), GP=0, Cq=K1 + K2 + K3, Ca=K1 + K2 + K3)
    return dict(family="cube-3", params=dict(k1=k1, k2=k2, K3=K3), n0=n0, servers=[dict(srv), dict(srv)],
                GQ=GQ(k1, k2, K3), GR=GR(K1, K2, K3), kc="perfect", kp="perfect")


PARAMS = [(10, 10, 954)]


def native_points():
    return [point(*p) for p in PARAMS]


# ----------------------------------------------------------------------------- small-case tests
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


def coords(k1, k2, K3, u):
    K1, K2 = 1 << k1, 1 << k2
    return u // (K1 * K2), (u // K1) % K2, u % K1          # (c, b, a)


def answer_sparse(k1, k2, K3, qbit, ones):
    """F(q, x) for the database x whose 1-positions are `ones`, by direct computation of the trilinear sums;
    qbit(j) is bit j of the query.  Returns the set of answer positions equal to 1."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    F = {}
    for u in ones:
        cc, b, a = coords(k1, k2, K3, u)
        al, be, ga = qbit(a), qbit(K1 + b), qbit(K1 + K2 + cc)
        for pos, bit in ((a, be & ga), (K1 + b, al & ga), (K1 + K2 + cc, al & be)):
            F[pos] = F.get(pos, 0) ^ bit
    return {pos for pos, bit in F.items() if bit}


def _cols_from_sets(sets, width):
    """Column j has bit e set iff j is in sets[e]."""
    cols = [0] * width
    for e, st in enumerate(sets):
        for j in st:
            cols[j] |= 1 << e
    return cols


def _check_protocol(k1, k2, K3, execs, scan_client=True):
    """execs: list of (i, z, ones) with z a coin string (integer).  Runs the query circuit, computes both servers'
    answers directly, runs the reconstruction circuit, all bit-sliced over the executions; asserts q2 = q1 XOR
    (e_a, e_b, e_c), the state literals are the minterms, the output is x_i, and (optionally) certifies the client
    circuits with _scan."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    nc = K1 + K2 + K3
    E = len(execs)
    mask = (1 << E) - 1
    cq, idx, coins, q1, q2, state = build_query(k1, k2, K3)
    cw = coins[0] + coins[1] + coins[2]
    qcols = dict(zip(idx, _cols_from_sets([[j for j in range(len(idx)) if (e[0] >> j) & 1] for e in execs], len(idx))))
    full = (1 << nc) - 1
    ones_rows = sum(1 << t for t, e in enumerate(execs) if e[1] == full)
    other = _cols_from_sets([[j for j in range(nc) if (e[1] >> j) & 1] if e[1] not in (0, full) else []
                             for e in execs], nc)
    zcols = [ones_rows | oc for oc in other]
    qcols.update(zip(cw, zcols))
    sw = [u for L in state for (u, _) in L]
    qouts = q2 + sw
    _, qval = evaluate_sliced(cq, qcols, qouts, mask)
    assert cq.size(qouts) == GQ(k1, k2, K3)
    unit = [0] * nc                                       # unit[j]: executions whose index selects position j
    for t, e in enumerate(execs):
        cc, b, a = coords(k1, k2, K3, e[0])
        for j in (a, K1 + b, K1 + K2 + cc):
            unit[j] |= 1 << t
    for j in range(nc):
        assert qval[q2[j]] == zcols[j] ^ unit[j], ("q2", k1, k2, K3, j)
    lits = [l for L in state for l in L]
    for j, (u, pol) in enumerate(lits):
        assert (qval[u] if pol else ~qval[u] & mask) == unit[j], ("state", k1, k2, K3, j)
    F1, F2 = [], []
    for t, (i, z, ones) in enumerate(execs):
        cc, b, a = coords(k1, k2, K3, i)
        flip = {a, K1 + b, K1 + K2 + cc}
        F1.append(answer_sparse(k1, k2, K3, lambda j: (z >> j) & 1, ones))
        F2.append(answer_sparse(k1, k2, K3, lambda j: ((z >> j) & 1) ^ (j in flip), ones))
    cr, st_in, F1w, F2w, out = build_reconstruct(k1, k2, K3)
    assert cr.size([out]) == GR(K1, K2, K3)
    rcols = {}
    for ws, L in zip(st_in, state):
        if len(ws) == 1:
            rcols[ws[0]] = qval[L[0][0]]
        else:
            for wv, (u, _) in zip(ws, L):
                rcols[wv] = qval[u]
    rcols.update(zip(F1w, _cols_from_sets(F1, nc)))
    rcols.update(zip(F2w, _cols_from_sets(F2, nc)))
    (got,), _ = evaluate_sliced(cr, rcols, [out], mask)
    expect = sum((1 << t) for t, (i, z, ones) in enumerate(execs) if i in ones)
    assert got == expect, ("protocol output", k1, k2, K3)
    if scan_client:
        assert not _scan(cq, qcols, qouts, mask), ("query circuit removable gate", k1, k2, K3)
        assert not _scan(cr, rcols, [out], mask), ("reconstruction removable gate", k1, k2, K3)
    return E


def _check_answer(k1, k2, K3, samples, scan=True):
    """samples: list of (q, db) with db an n0-bit integer.  Answer circuit vs direct computation; optional scan."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    n0, nc = K1 * K2 * K3, K1 + K2 + K3
    ca, (al, be, ga), x, F = build_answer(k1, k2, K3)
    assert ca.size(F) == GA(K1, K2, K3)
    E = len(samples)
    mask = (1 << E) - 1
    cols = dict(zip(al + be + ga, _cols_from_sets([[j for j in range(nc) if (s[0] >> j) & 1] for s in samples], nc)))
    cols.update(zip(x, _cols_from_sets([[u for u in range(n0) if (s[1] >> u) & 1] for s in samples], n0)))
    outs, _ = evaluate_sliced(ca, cols, F, mask)
    for e, (q, db) in enumerate(samples):
        want = answer_sparse(k1, k2, K3, lambda j: (q >> j) & 1, [u for u in range(n0) if (db >> u) & 1])
        assert {j for j, o in enumerate(outs) if (o >> e) & 1} == want, ("answer", k1, k2, K3, e)
    if scan:
        assert not _scan(ca, cols, F, mask), ("answer circuit removable gate", k1, k2, K3)
    return E


def _prng(seed):
    s = seed
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        yield s >> 11


EXHAUSTIVE = (1, 1, 2)                 # every index, coin string and database; every query and database
WITNESS_CASES = [(1, 1, 4), (1, 2, 8), (2, 2, 14), (3, 3, 15), (2, 3, 26), (3, 2, 30), (2, 2, 2)]
DECODER_CASES = [(k, K) for k in range(1, 9) for K in range((1 << (k - 1)) + 1, (1 << k) + 1) if admissible(k, K)]


def _witness_execs(k1, k2, K3, index_list, g, ncoins=3):
    """For each index i = (c, b, a): coin strings 0, 1^nc and `ncoins` pseudo-random ones; databases {}, {i},
    {(c, b, a+1)}, {(c, b+1, a)}, {(c+1, b, a)} (coordinates mod K), and {i, (c, b, a+1)}."""
    K1, K2, K3, k3 = dims(k1, k2, K3)
    nc = K1 + K2 + K3
    ex = []
    for i in index_list:
        cc, b, a = coords(k1, k2, K3, i)
        alt = [cc * K1 * K2 + b * K1 + (a + 1) % K1, cc * K1 * K2 + ((b + 1) % K2) * K1 + a,
               ((cc + 1) % K3) * K1 * K2 + b * K1 + a]
        dbs = [[], [i]] + [[u] for u in alt] + [[i, alt[0]]]
        zs = [0, (1 << nc) - 1] + [next(g) % (1 << nc) for _ in range(ncoins)]
        for z in zs:
            for d in dbs:
                ex.append((i, z, d))
    return ex


def small_case_test():
    rep = {}
    # 1. decoders alone: every admissible (k, K) with k <= 8, every value v < K: function, count, exact scan
    for k, K in DECODER_CASES:
        c = Circuit()
        bits = [c.input() for _ in range(k)]
        L = build_rdecoder(c, bits, K)
        mask = (1 << K) - 1
        cols = {u: sum(((v >> j) & 1) << v for v in range(K)) for j, u in enumerate(bits)}
        outs = [u for (u, _) in L]
        _, val = evaluate_sliced(c, cols, outs, mask)
        for v, (u, pol) in enumerate(L):
            lv = val[u] if pol else ~val[u] & mask
            assert lv == 1 << v, ("decoder", k, K, v)
        assert c.size(outs) == RDec(k, K)
        if k >= 2:
            assert not _scan(c, cols, outs, mask), ("decoder removable gate", k, K)
    rep["decoder_cases"] = len(DECODER_CASES)
    # 2. exhaustive protocol at (1, 1, 2): all indices x all coins x all databases; all three circuits scanned
    k1, k2, K3 = EXHAUSTIVE
    K1, K2, K3_, k3 = dims(k1, k2, K3)
    n0, nc = K1 * K2 * K3, K1 + K2 + K3
    execs = [(i, z, [u for u in range(n0) if (d >> u) & 1]) for d in range(1 << n0) for z in range(1 << nc)
             for i in range(n0)]
    rep["exhaustive_protocol_executions"] = _check_protocol(k1, k2, K3, execs)
    rep["exhaustive_answer_executions"] = _check_answer(k1, k2, K3, [(q, d) for d in range(1 << n0)
                                                                       for q in range(1 << nc)])
    # 3. witness-certified cases: every index; scan certificates for all three circuits
    g = _prng(2026)
    wex = 0
    for p in WITNESS_CASES:
        K1, K2, K3, k3 = dims(*p)
        n0, nc = K1 * K2 * K3, K1 + K2 + K3
        wex += _check_protocol(*p, _witness_execs(*p, range(n0), g))
        samples = [(next(g) % (1 << nc), sum((next(g) & 1) << u for u in range(n0))) for _ in range(96)]
        samples += [(next(g) % (1 << nc), 1 << (next(g) % n0)) for _ in range(32)]
        wex += _check_answer(*p, samples)
    rep["witness_cases"] = len(WITNESS_CASES)
    rep["witness_executions"] = wex
    # 4. closed forms against built circuits (answer circuit up to n0 = 4096)
    cnt = 0
    for k1 in range(1, 5):
        for k2 in range(1, 5):
            for K3 in (2, 4, 8, 14, 15, 16, 26, 30, 32):
                K1, K2 = 1 << k1, 1 << k2
                if K1 * K2 * K3 <= 4096:
                    ca, _, _, F = build_answer(k1, k2, K3)
                    assert ca.size(F) == GA(K1, K2, K3)
                cq, idx, coins, q1, q2, state = build_query(k1, k2, K3)
                assert cq.size(q2 + [u for L in state for (u, _) in L]) == GQ(k1, k2, K3)
                cr, st_in, F1, F2, out = build_reconstruct(k1, k2, K3)
                assert cr.size([out]) == GR(K1, K2, K3)
                cnt += 1
    rep["closed_form_count_checks"] = cnt
    for p in PARAMS:
        assert params_ok(*p)
    return rep


def listed_point_client_certificate():
    """At each listed point: build the query and reconstruction circuits, check their gate counts against the
    closed forms, run the protocol (direct answers on sparse databases) on 1,024 indices covering every value of
    a, b and c, and certify that no client gate is removable by {0, 1, a, ~a, b, ~b} (explicit refuting
    executions for every replacement)."""
    out = []
    for p in PARAMS:
        K1, K2, K3, k3 = dims(*p)
        g = _prng(77)
        M = max(K1, K2, K3)
        idx = sorted({((t * mc + oc) % K3) * K1 * K2 + ((t * mb + ob) % K2) * K1 + ((t * ma + oa) % K1)
                      for (ma, oa, mb, ob, mc, oc) in ((1, 0, 37, 0, 1, 0), (5, 3, 1, 7, 11, 1), (3, 1, 13, 2, 1, 5))
                      for t in range(M)})
        E = _check_protocol(*p, _witness_execs(*p, idx, g, ncoins=0))
        out.append({"params": list(p), "indices": len(idx), "executions": E, "GQ": GQ(*p), "GR": GR(K1, K2, K3),
                    "removable_client_gates": 0})
    return out


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": small_case_test()}))
    elif mode == "listed_point_client_certificate":
        print(json.dumps({"mode": mode, "passed": True, "certificates": listed_point_client_certificate()}))
    elif mode == "size":
        out = []
        for pt in native_points():
            s1, s2 = pt["servers"]
            pr = pt["params"]
            out.append({
                "id": "cube_%d_%d_%d" % (1 << pr["k1"], 1 << pr["k2"], pr["K3"]),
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
