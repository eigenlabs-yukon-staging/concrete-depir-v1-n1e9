"""Cost script: the two-server cube scheme (CGKS dimension 3) with precomputed subset sums (Beimel-Ishai-Malkin)
and a shared zero block reached through computed read addresses.

rules.md revision 6.4.  Standard library only, exact integers, deterministic.

Parameters: integers k1, k2 >= 1, K3 >= 2 with (ceil(log2 K3), K3) admissible (as in the cube scheme), t >= 1, and
    K1 K2 >= w;  K1 = 2^k1, K2 = 2^k2, n0 = K1 K2 K3; index i = c K1 K2 + b K1 + a (wiring).
Layout (both servers): block 0 is the zero block.  m1 = ceil(K1 K2 / w), m2 = ceil(K2 K3 / w); the c-coordinates
    are cut into G1 = ceil(K3/t) groups and the a-coordinates into G2 = ceil(K1/t) groups of t (last group shorter);
    for every group g, part k and non-empty subset T of the group, part k of Y1_{g,T}[b K1 + a] = XOR_{c in T}
    x[c,b,a] (structure 1) resp. Y2_{g,T}[c K2 + b] = XOR_{a in T} x[c,b,a] (structure 2) is block s(g, k) + T - 1,
    runs of 2^(group size) - 1 blocks stored consecutively from block 1 (structure 2 first).
Answer: one read per (group, part) at address 0 if the group's query bits T are 0 and s + T - 1 otherwise
    (build_addr_run: constant base + offset; no gate for group size 1, otherwise an OR chain nz and gates
    T_j OR NOT nz, shared by the group's runs);  Y = XOR over groups of structure-1 reads = XOR_c gamma'_c x;
    Z = XOR over groups of structure-2 reads;
    FB[b] = XOR_a alpha'_a Y[b,a],  FA[a] = XOR_b beta'_b Y[b,a],  FC[c] = XOR_b beta'_b Z[c,b].
Per server (w = 32768):
    S = w (1 + m1 Sigma1 + m2 Sigma2) - (w m1 - K1 K2)  (the last term is 0 when K1 K2 >= w),
        Sigma = sum over groups of 2^(group size) - 1
    R = B = G1 m1 + G2 m2,  U = G1 K1 K2 + G2 K2 K3  (worst cases)
    G_A = (G1 + 3) K1 K2 + G2 K2 K3 + (K2 - 1) K3 - K1 - K2 + A,  A = pz_addr_total (address gates)
    G_P = Pi1 K1 K2 + Pi2 K2 K3,  Pi = sum over groups of (2^s - s - 1), s the group size
    C_q = C_a = K1 + K2 + K3
Client (identical to the cube scheme):
    G_Q = Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3,   G_R = 3 (K1 + K2 + K3) - 1
Errors: perfect correctness, perfect privacy.

All builders take the block width w as a parameter; the theorem uses w = 32768 and the tests use the same code at
small w.  small_case_test() checks the client circuits (as in the cube scheme) and the precomputed store / answer
circuits (counts against the closed forms, every read address computed by the built address subcircuits on every
value of its group's bits, answers against the direct trilinear formula, exact removable-gate scans) and the
address subcircuits; listed_point_client_certificate() certifies the client circuits and every address subcircuit
at the listed points.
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
def GQ(k1, k2, K3):
    K1, K2, K3, k3 = dims(k1, k2, K3)
    return Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3


def GR(K1, K2, K3):
    return 3 * (K1 + K2 + K3) - 1


def native_points():
    return [pc_point(*q) for q in PC_PARAMS]


# ----------------------------------------------------------------------------- small-case tests
# ============================================================================= precomputed cube (new)
def gsizes(K, t):
    """Sizes of the groups of t consecutive coordinates of a K-range (the last group may be shorter)."""
    return [t] * (K // t) + ([K % t] if K % t else [])


def pz_layout(k1, k2, K3, t, w=W):
    """Block layout of DS (both servers identical).
    Block 0 is the zero block.  Structure 2 (for FC): groups of t consecutive a-coordinates (sizes gsizes(K1, t));
    for group g (size t_g) and part k < m2 = ceil(K2 K3 / w), the run of 2^t_g - 1 blocks starting at
    start2[g][k] holds, at block start2[g][k] + T - 1 (1 <= T < 2^t_g), bits [k w, (k+1) w) of the record
    Y2_{g,T}[p] = XOR_{a in T} x[c, b, a], p = c K2 + b < K2 K3.  Structure 1 (for FA, FB) follows: groups of t
    consecutive c-coordinates (sizes gsizes(K3, t)), parts k < m1 = ceil(K1 K2 / w), records
    Y1_{g,T}[p] = XOR_{c in T} x[c, b, a], p = b K1 + a < K1 K2.  Runs are stored consecutively from block 1 in
    the order (structure 2, g, k), then (structure 1, g, k).  The stored length S stops at the last record bit of
    the final block (part m1 - 1 of the last run of structure 1), so every stored alignment gap is followed by a
    further record part."""
    K1, K2 = 1 << k1, 1 << k2
    m1, m2 = -(-K1 * K2 // w), -(-K2 * K3 // w)
    g1, g2 = gsizes(K3, t), gsizes(K1, t)
    off = 1
    start2 = []
    for tg in g2:
        start2.append([])
        for k in range(m2):
            start2[-1].append(off)
            off += (1 << tg) - 1
    start1 = []
    for tg in g1:
        start1.append([])
        for k in range(m1):
            start1[-1].append(off)
            off += (1 << tg) - 1
    S = off * w - (m1 * w - K1 * K2)
    return dict(K1=K1, K2=K2, K3=K3, m1=m1, m2=m2, g1=g1, g2=g2, start1=start1, start2=start2, blocks=off, S=S)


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


def pz_addr_total(k1, k2, K3, t, w=W):
    L = pz_layout(k1, k2, K3, t, w)
    return (sum(group_addr_count(L["start2"][g], tg) for g, tg in enumerate(L["g2"]))
            + sum(group_addr_count(L["start1"][g], tg) for g, tg in enumerate(L["g1"])))


def build_store(k1, k2, K3, t, w=W):
    """Preprocessing circuit: inputs x (n0 wires, x[c, b, a] = x[c K1 K2 + b K1 + a]); outputs the S stored bits
    (ZERO for the zero block and the alignment gaps).  Within each group, the record of T with |T| >= 2 is the
    record of T minus its top element XOR one database bit per position (one XOR gate)."""
    L = pz_layout(k1, k2, K3, t, w)
    K1, K2 = L["K1"], L["K2"]
    c = Circuit()
    x = [c.input() for _ in range(K1 * K2 * K3)]
    ds = [ZERO] * L["S"]
    a0 = 0
    for g, tg in enumerate(L["g2"]):
        rec = {0: [ZERO] * (K2 * K3)}
        for T in range(1, 1 << tg):
            j = T.bit_length() - 1
            a = a0 + j
            rec[T] = [c.XOR(rec[T ^ (1 << j)][p], x[(p // K2) * K1 * K2 + (p % K2) * K1 + a]) for p in range(K2 * K3)]
            for p in range(K2 * K3):
                k, r = divmod(p, w)
                ds[(L["start2"][g][k] + T - 1) * w + r] = rec[T][p]
        a0 += tg
    c0 = 0
    for g, tg in enumerate(L["g1"]):
        rec = {0: [ZERO] * (K1 * K2)}
        for T in range(1, 1 << tg):
            j = T.bit_length() - 1
            cc = c0 + j
            rec[T] = [c.XOR(rec[T ^ (1 << j)][p], x[cc * K1 * K2 + p]) for p in range(K1 * K2)]
            for p in range(K1 * K2):
                k, r = divmod(p, w)
                ds[(L["start1"][g][k] + T - 1) * w + r] = rec[T][p]
        c0 += tg
    return c, x, ds


def build_answer_pc(k1, k2, K3, t, w=W):
    """Answer circuit: inputs the query (alpha, beta, gamma) and the read outputs.  Reads: for every group g of
    structure 1 and k < m1, one read whose address (build_addr_run on the gamma wires of group g) is
    start1[g][k] + T - 1 if T != 0 and 0 (the zero block) if T = 0; likewise for structure 2 with the alpha wires.
    Y[p] = XOR_g read1(g, p // w)[p mod w] = XOR_c gamma_c x[c, b, a]  (p = b K1 + a),
    Z[p] = XOR_g read2(g, p // w)[p mod w] = XOR_a alpha_a x[c, b, a]  (p = c K2 + b),
    FB[b] = XOR_a (alpha_a AND Y[b K1 + a]),  FA[a] = XOR_b (beta_b AND Y[b K1 + a]),
    FC[c] = XOR_b (beta_b AND Z[c K2 + b]).
    Returns (circuit, (alpha, beta, gamma), reads, outputs FA + FB + FC, address wires); reads = list of
    (base, offset wires (LSB first), w output wires, intended-address function of T)."""
    L = pz_layout(k1, k2, K3, t, w)
    K1, K2 = L["K1"], L["K2"]
    c = Circuit()
    alpha = [c.input() for _ in range(K1)]
    beta = [c.input() for _ in range(K2)]
    gamma = [c.input() for _ in range(K3)]
    reads, awires = [], []

    def xor_chain(terms):
        acc = terms[0]
        for u in terms[1:]:
            acc = c.XOR(acc, u)
        return acc

    R2, a0 = [], 0
    for g, tg in enumerate(L["g2"]):
        row = []
        for k in range(L["m2"]):
            base, off = build_addr_run(c, alpha[a0:a0 + tg], L["start2"][g][k])
            outs = [c.input() for _ in range(w)]
            reads.append((base, off, outs, (L["start2"][g][k], alpha[a0:a0 + tg])))
            awires += [u for u in off if u >= 0]
            row.append(outs)
        R2.append(row)
        a0 += tg
    R1, c0 = [], 0
    for g, tg in enumerate(L["g1"]):
        row = []
        for k in range(L["m1"]):
            base, off = build_addr_run(c, gamma[c0:c0 + tg], L["start1"][g][k])
            outs = [c.input() for _ in range(w)]
            reads.append((base, off, outs, (L["start1"][g][k], gamma[c0:c0 + tg])))
            awires += [u for u in off if u >= 0]
            row.append(outs)
        R1.append(row)
        c0 += tg
    Y = [xor_chain([R1[g][p // w][p % w] for g in range(len(L["g1"]))]) for p in range(K1 * K2)]
    Z = [xor_chain([R2[g][p // w][p % w] for g in range(len(L["g2"]))]) for p in range(K2 * K3)]
    FB = [xor_chain([c.AND(alpha[a], Y[b * K1 + a]) for a in range(K1)]) for b in range(K2)]
    FA = [xor_chain([c.AND(beta[b], Y[b * K1 + a]) for b in range(K2)]) for a in range(K1)]
    FC = [xor_chain([c.AND(beta[b], Z[cc * K2 + b]) for b in range(K2)]) for cc in range(K3)]
    return c, (alpha, beta, gamma), reads, FA + FB + FC, awires


def pc_counts(k1, k2, K3, t, w=W):
    """Exact expressions (per server): S, R = B, U, G_A, G_P (computed from the parameters, independently of the
    layout lists)."""
    K1, K2 = 1 << k1, 1 << k2
    m1, m2 = -(-K1 * K2 // w), -(-K2 * K3 // w)
    g1, g2 = gsizes(K3, t), gsizes(K1, t)
    G1, G2 = len(g1), len(g2)
    S = w * (1 + m1 * sum((1 << s) - 1 for s in g1) + m2 * sum((1 << s) - 1 for s in g2)) - (m1 * w - K1 * K2)
    R = G1 * m1 + G2 * m2
    U = G1 * K1 * K2 + G2 * K2 * K3
    GA = ((G1 - 1) * K1 * K2 + (G2 - 1) * K2 * K3 + 2 * K1 * K2 + (K1 - 1) * K2 + (K2 - 1) * K1
          + K2 * K3 + (K2 - 1) * K3 + pz_addr_total(k1, k2, K3, t, w))
    GP = sum((1 << s) - s - 1 for s in g1) * K1 * K2 + sum((1 << s) - s - 1 for s in g2) * K2 * K3
    return dict(S=S, R=R, B=R, U=U, GA=GA, GP=GP)


def pc_ok(k1, k2, K3, t, w=W):
    return params_ok(k1, k2, K3) and t >= 1 and K3 >= 2


def pc_point(k1, k2, K3, t, w=W):
    assert pc_ok(k1, k2, K3, t, w) and (1 << (k1 + k2)) >= w    # theorem range (listed points)
    K1, K2 = 1 << k1, 1 << k2
    cnt = pc_counts(k1, k2, K3, t, w)
    srv = dict(cnt, Cq=K1 + K2 + K3, Ca=K1 + K2 + K3)
    return dict(family="pcubez", params=dict(k1=k1, k2=k2, K3=K3, t=t), n0=K1 * K2 * K3,
                servers=[dict(srv), dict(srv)], GQ=GQ(k1, k2, K3), GR=GR(K1, K2, K3), kc="perfect", kp="perfect")


PC_PARAMS = [(10, 10, 954, t) for t in (1, 2, 3)]


def pc_id(p):
    pr = p["params"]
    return "pcubez_%d_%d_%d_t%d" % (1 << pr["k1"], 1 << pr["k2"], pr["K3"], pr["t"])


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
    # 3. witness-certified cases: every index; scan certificates for all three circuits
    g = _prng(2026)
    wex = 0
    for p in WITNESS_CASES:
        K1, K2, K3, k3 = dims(*p)
        n0, nc = K1 * K2 * K3, K1 + K2 + K3
        wex += _check_protocol(*p, _witness_execs(*p, range(n0), g))
    rep["witness_cases"] = len(WITNESS_CASES)
    rep["witness_executions"] = wex
    # 4. closed forms against built circuits (answer circuit up to n0 = 4096)
    cnt = 0
    for k1 in range(1, 5):
        for k2 in range(1, 5):
            for K3 in (2, 4, 8, 14, 15, 16, 26, 30, 32):
                K1, K2 = 1 << k1, 1 << k2
                cq, idx, coins, q1, q2, state = build_query(k1, k2, K3)
                assert cq.size(q2 + [u for L in state for (u, _) in L]) == GQ(k1, k2, K3)
                cr, st_in, F1, F2, out = build_reconstruct(k1, k2, K3)
                assert cr.size([out]) == GR(K1, K2, K3)
                cnt += 1
    rep["closed_form_count_checks"] = cnt
    rep.update(pc_small_case_test())
    return rep


# ----------------------------------------------------------------------------- tests of the precomputed cube
def pz_check_addresses(k1, k2, K3, t, w, ac, reads):
    """Every read's offset subcircuit on every value of its group's query bits T (all groups enumerate their T in
    parallel over 2^t lanes): address = base + offset equals 0 for T = 0 and start + T - 1 otherwise, inside
    [0, ceil(S / w)); the non-zero address ranges [start, start + 2^tg - 2] of the runs are pairwise disjoint.
    Returns {read index: [address for T = 0, 1, ..]}."""
    L = pz_layout(k1, k2, K3, t, w)
    nblk = -(-L["S"] // w)
    E = 1 << t
    mask = (1 << E) - 1
    cols = {v: 0 for v, nd in enumerate(ac.nodes) if nd[0] == "in"}
    for base, off, outs, (start, Tw) in reads:
        tg = len(Tw)
        for j, u in enumerate(Tw):
            cols[u] = sum(1 << v for v in range(E) if ((v % (1 << tg)) >> j) & 1)
    _, val = evaluate_sliced(ac, cols, [], mask)
    table = {}
    rng = []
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


def pz_addr_group_test(k1, k2, K3, t, w=W):
    """Each group's address subcircuit (all its parts, built together so that shared gates merge) on every T:
    exact offsets (checked through pz_check_addresses on the full answer circuit at small parameters, and here on
    the isolated subcircuit), gate count group_addr_count, no NOT gate, and the exact single-gate scan _scan with
    the offset bits as outputs.  Returns the number of (group, T) evaluations."""
    L = pz_layout(k1, k2, K3, t, w)
    n = 0
    for starts_l, sizes in ((L["start2"], L["g2"]), (L["start1"], L["g1"])):
        for g, tg in enumerate(sizes):
            c = Circuit()
            T = [c.input() for _ in range(tg)]
            outs, offs = [], []
            for s in starts_l[g]:
                base, off = build_addr_run(c, T, s)
                offs.append((s, base, off))
                outs += [u for u in off if u >= 0]
            outs = sorted(set(outs))
            assert c.size(outs) == group_addr_count(starts_l[g], tg), ("group addr count", g)
            assert all(nd[0] != "not" for nd in c.nodes), "NOT gate"
            E = 1 << tg
            mask = (1 << E) - 1
            cols = {u: sum(1 << v for v in range(E) if (v >> j) & 1) for j, u in enumerate(T)}
            _, val = evaluate_sliced(c, cols, outs, mask)
            for s, base, off in offs:
                for v in range(E):
                    o = sum(((1 if u == ONE else 0 if u == ZERO else (val[u] >> v) & 1) << j)
                            for j, u in enumerate(off))
                    assert base + o == (0 if v == 0 else s + v - 1), ("group addr", g, s, v)
            gates = [u for u in c.reachable(outs) if c.nodes[u][0] == "g"]
            if gates:
                assert not _scan(c, cols, outs, mask), ("addr removable", g)
            n += E
    return n


def _pc_answer_check(k1, k2, K3, t, w, samples, scan=True):
    """samples: list of (q, db) (q a (K1+K2+K3)-bit integer, db an n0-bit integer).  Preprocess db with the built
    store circuit, perform the reads at the addresses computed by the answer circuit's address subcircuits
    (pz_check_addresses: exact on every T), evaluate the built answer circuit, and compare with the direct
    trilinear answer (answer_sparse).  Gate counts equal the exact expressions; optional exact scans of the answer
    circuit (read outputs as inputs) and of the store circuit over the given executions."""
    K1, K2 = 1 << k1, 1 << k2
    n0, nc = K1 * K2 * K3, K1 + K2 + K3
    cnt = pc_counts(k1, k2, K3, t, w)
    sc, sx, ds = build_store(k1, k2, K3, t, w)
    assert len(ds) == cnt["S"] and ds[-1] >= 0, "S"
    souts = [u for u in ds if u >= 0]
    assert sc.size(souts) == cnt["GP"], "GP"
    ca, (al, be, ga), reads, F, awires = build_answer_pc(k1, k2, K3, t, w)
    assert len(reads) == cnt["R"], "R"
    assert ca.size(F + awires) == cnt["GA"], ("GA", ca.size(F + awires), cnt["GA"])
    table = pz_check_addresses(k1, k2, K3, t, w, ca, reads)
    E = len(samples)
    mask = (1 << E) - 1
    qw = al + be + ga
    qcols = _cols_from_sets([[j for j in range(nc) if (s[0] >> j) & 1] for s in samples], nc)
    xcols = _cols_from_sets([[u for u in range(n0) if (s[1] >> u) & 1] for s in samples], n0)
    _, sval = evaluate_sliced(sc, dict(zip(sx, xcols)), [], mask)
    dsv = [sval[u] if u >= 0 else 0 for u in ds]
    cols = dict(zip(qw, qcols))
    for r, (base, off, outs, (start, Tw)) in enumerate(reads):
        tg = len(Tw)
        acc = [0] * w
        for T in range(1 << tg):
            sel = mask
            for j, u in enumerate(Tw):
                sel &= cols[u] if (T >> j) & 1 else ~cols[u] & mask
            if not sel:
                continue
            b0 = table[r][T] * w
            for k in range(w):
                if b0 + k < len(dsv):
                    acc[k] |= sel & dsv[b0 + k]
        for u, col in zip(outs, acc):
            cols[u] = col
    outs, _ = evaluate_sliced(ca, cols, F, mask)
    for e, (q, db) in enumerate(samples):
        want = answer_sparse(k1, k2, K3, lambda j: (q >> j) & 1, [u for u in range(n0) if (db >> u) & 1])
        assert {j for j, o in enumerate(outs) if (o >> e) & 1} == want, ("pc answer", k1, k2, K3, t, w, e)
    if scan:
        assert not _scan(ca, cols, F, mask), ("pc answer removable gate", k1, k2, K3, t, w)
        assert not _scan(sc, dict(zip(sx, xcols)), souts, mask), ("pc store removable gate", k1, k2, K3, t, w)
    return E


PC_EXHAUSTIVE = [(1, 1, 2, 2, 2), (1, 1, 2, 1, 2)]
# Linearity-exhaustive cases: for a fixed query the stored records, the reads and the answer are linear in x, so
# checking every query against the zero database and every unit database certifies the answer on every database.
PC_LINEAR = [(1, 1, 3, 2, 2), (2, 1, 3, 2, 4), (2, 1, 5, 2, 4), (1, 1, 5, 3, 2), (2, 2, 3, 2, 4), (1, 1, 5, 2, 8), (2, 1, 3, 3, 16),
             (1, 1, 3, 1, 2), (2, 1, 5, 1, 4), (2, 2, 3, 1, 4), (2, 1, 7, 3, 2)]
PC_SAMPLE_CASES = [(1, 1, 3, 2, 2), (1, 2, 3, 2, 4), (2, 1, 5, 2, 4), (2, 2, 5, 2, 8), (2, 2, 7, 3, 8),
                   (2, 2, 6, 4, 4), (3, 2, 5, 3, 8), (2, 3, 9, 2, 16), (1, 1, 5, 3, 2), (2, 2, 4, 3, 32),
                   (2, 2, 5, 1, 4), (3, 2, 7, 1, 8), (3, 3, 9, 3, 4)]
PZ_ADDR_CASES = [(4, 4, 37, 2, 4), (4, 4, 37, 3, 4), (5, 3, 61, 3, 2), (3, 5, 40, 4, 8), (4, 4, 23, 5, 2), (6, 2, 19, 6, 4)]


def pc_small_case_test():
    rep = {}
    ex0 = 0
    for k1, k2, K3, t, w in PC_EXHAUSTIVE:
        K1, K2 = 1 << k1, 1 << k2
        n0, nc = K1 * K2 * K3, K1 + K2 + K3
        ex0 += _pc_answer_check(k1, k2, K3, t, w, [(q, d) for d in range(1 << n0) for q in range(1 << nc)])
    rep["pc_exhaustive_answer_executions"] = ex0
    lex = 0
    for p in PC_LINEAR:
        k1, k2, K3, t, w = p
        K1, K2 = 1 << k1, 1 << k2
        n0, nc = K1 * K2 * K3, K1 + K2 + K3
        lex += _pc_answer_check(k1, k2, K3, t, w, [(q, d) for d in [0] + [1 << u for u in range(n0)]
                                                   for q in range(1 << nc)])
    rep["pc_linear_cases"] = len(PC_LINEAR)
    rep["pc_linear_exhaustive_executions"] = lex
    g = _prng(4242)
    ex = 0
    for p in PC_SAMPLE_CASES:
        k1, k2, K3, t, w = p
        K1, K2 = 1 << k1, 1 << k2
        n0, nc = K1 * K2 * K3, K1 + K2 + K3
        smp = [(0, 0), ((1 << nc) - 1, (1 << n0) - 1)]
        smp += [(next(g) % (1 << nc), sum((next(g) & 1) << u for u in range(n0))) for _ in range(160)]
        smp += [(next(g) % (1 << nc), 1 << u) for u in range(n0)]
        smp += [((1 << nc) - 1 - (1 << j), next(g) % (1 << n0)) for j in range(nc)]
        smp += [(1 << j, next(g) % (1 << n0)) for j in range(nc)]
        ex += _pc_answer_check(k1, k2, K3, t, w, smp)
    rep["pc_sample_cases"] = len(PC_SAMPLE_CASES)
    rep["pc_sample_executions"] = ex
    # closed forms against built circuits on a wider range
    cnt = 0
    for k1 in (1, 2, 3):
        for k2 in (1, 2, 3):
            for K3 in (2, 3, 5, 6, 7, 9):
                for t in (1, 2, 3, 4, 5):
                    for w in (2, 4, 8, 16, 64):
                        if (1 << (k1 + k2)) * K3 > 600 or not pc_ok(k1, k2, K3, t, w):
                            continue
                        cn = pc_counts(k1, k2, K3, t, w)
                        sc, sx, ds = build_store(k1, k2, K3, t, w)
                        assert len(ds) == cn["S"] and sc.size([u for u in ds if u >= 0]) == cn["GP"]
                        ca, _, reads, F, aw = build_answer_pc(k1, k2, K3, t, w)
                        assert ca.size(F + aw) == cn["GA"] and len(reads) == cn["R"]
                        pz_check_addresses(k1, k2, K3, t, w, ca, reads)
                        cnt += 1
    rep["pc_closed_form_checks"] = cnt
    na = 0
    for p in PZ_ADDR_CASES:
        na += pz_addr_group_test(*p)
    rep["pz_addr_group_evaluations"] = na
    for p in PC_PARAMS:
        assert pc_ok(*p)
    return rep


def listed_point_client_certificate():
    """At each listed point: build the query and reconstruction circuits, check their gate counts against the
    closed forms, run the protocol (direct answers on sparse databases) on 3,072 indices covering every value of
    a, b and c, and certify that no client gate is removable by {0, 1, a, ~a, b, ~b} (explicit refuting
    executions for every replacement)."""
    out = []
    for p in sorted({q[:3] for q in PC_PARAMS}):
        K1, K2, K3, k3 = dims(*p)
        g = _prng(77)
        M = max(K1, K2, K3)
        idx = sorted({((t * mc + oc) % K3) * K1 * K2 + ((t * mb + ob) % K2) * K1 + ((t * ma + oa) % K1)
                      for (ma, oa, mb, ob, mc, oc) in ((1, 0, 37, 0, 1, 0), (5, 3, 1, 7, 11, 1), (3, 1, 13, 2, 1, 5))
                      for t in range(M)})
        E = _check_protocol(*p, _witness_execs(*p, idx, g, ncoins=0))
        out.append({"params": list(p), "indices": len(idx), "executions": E, "GQ": GQ(*p), "GR": GR(K1, K2, K3),
                    "removable_client_gates": 0})
    for q in PC_PARAMS:
        ev = pz_addr_group_test(*q)
        out.append({"params": list(q), "address_group_evaluations": ev, "address_gates": pz_addr_total(*q),
                    "removable_address_gates": 0})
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
            out.append({
                "id": pc_id(pt),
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
