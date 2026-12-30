"""Cost script: two-server square-root PIR with group subset sums and a shared zero block (4 KiB rows).
rules.md revision 6.4.  Standard library only, exact integers, deterministic.

Layout.  The database x (n0 = K1 w bits) is cut into K1 rows of w = 32768 bits (row b = bits [b w, (b+1) w));
index i = b * w + a with a = i mod w (low 15 index bits) and b = i >> 15.

Scheme Z_t (t >= 1, G >= 2 groups, K1 = G t rows).  Row b = g t + j lies in group g, position j;
  X_g(T) = XOR_{j in T} row_{g t + j} for T in {0,1}^t (T read as a t-bit integer).
  Storage (both servers identical): block 0 is the zero block; block (2^t - 1) g + T holds X_g(T) for 1 <= T < 2^t.
  Query: coins s in {0,1}^K1; q_1 = s, q_2 = s XOR e_b.
  Answer: a_j = XOR_g X_g(T_g), T_g = the t query bits of group g; read g addresses 0 if T_g = 0 and
  (2^t - 1) g + T_g otherwise (base + computed offset, build_addr: no gate for t = 1 or g = 0, otherwise
  (t - 1) + popcount(g mod 2^t) + nb_t(g) gates), then a chain of G - 1 bitwise XORs.
  Reconstruct: row = a_1 XOR a_2 (w gates), output row[a] with the selector of the split download
  (decoder on the low lam_s bits, AND-OR rows, multiplexer tree; lam_s = 8).

Per server (w = 32768):
  S = (1 + (2^t - 1) G) w,  R = B = G,  U = G w,  G_A = (G - 1) w + sum_g c_t(g),  G_P = G w (2^t - t - 1),
  C_q = G t,  C_a = w.
Client:
  G_Q = K1 + PDec(lam_b, K1),   lam_b = ceil(log2 K1)
  G_R = w + Dec(lam_s) + 2^(15 - lam_s) (2^(lam_s + 1) - 1) + 3 (2^(15 - lam_s) - 1),  lam_s = 8:  G_R = 98,861.
  PDec(1, 2) = 0;  for lam >= 2, 2^(lam-1) < N <= 2^lam, lo = ceil(lam/2), hi = floor(lam/2),
    H = ceil(N / 2^lo), c = N - (H - 1) 2^lo:
    PDec(lam, N) = N - [c = 1] - [H = 2] (2^lo - c) + PDec(hi, H) + PDec(lo, 2^lo)
  Dec(k) = PDec(k, 2^k), i.e. Dec(1) = 0, Dec(k) = 2^k + Dec(ceil(k/2)) + Dec(floor(k/2)).
Errors: perfect correctness, perfect privacy.

The script builds the query, reconstruction and address circuits gate by gate (folding / merging builder with
the semantics of checkers/reference_circuits.py) and checks their counts at the listed points; small_case_test()
runs the whole protocol (preprocessing, query, address + answer, reconstruct circuits) at small block widths on every
index and every coin string, and scans the built circuits for removable gates over all valid inputs.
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


# ----------------------------------------------------------------------------- reconstruction circuit
def build_mux_tree(c, items, t):
    """reference_circuits.build_mux_tree for 1-bit strings: select items[h] by index wires t (LSB first)."""
    items = list(items)
    level = 0
    while len(items) > 1:
        nxt = [c.MUX(t[level], items[a], items[a + 1]) for a in range(0, len(items) - 1, 2)]
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def build_decoder(c, bits):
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
    lo = build_decoder(c, bits[:k1])
    hi = build_decoder(c, bits[k1:])
    out = []
    for b in range(1 << k):
        (u, pu), (v, pv) = lo[b & ((1 << k1) - 1)], hi[b >> k1]
        table = 1 << (2 * pu + pv)                   # f(x, y) = [x == pu and y == pv]
        out.append((c.gate(table, u, v), 1))
    return out




def build_pdec(c, bits, N):
    """Minterm literals e_0 .. e_{N-1} of the lam = len(bits) wires (LSB first), valid inputs < N,
    2^(lam-1) < N <= 2^lam.  Returns a list of signed literals (wire, polarity), e_v = [input = v] on every valid
    input.  lam = 1: the literals NOT x, x.  lam >= 2: lo = ceil(lam/2) low bits (full decoder), hi = floor(lam/2)
    high bits (partial decoder on H = ceil(N / 2^lo) values); e_v = hi(v >> lo) AND lo(v mod 2^lo), except
      (i)  c = 1 (one valid low value under the top high value):  e_{N-1} = hi(H - 1);
      (ii) H = 2 (one valid high value, 0, above the low values v >= c):  e_v = lo(v) for c <= v < 2^lo.
    """
    lam = len(bits)
    assert lam >= 1 and (1 << (lam - 1)) < N <= (1 << lam)
    if lam == 1:
        return [(bits[0], 0), (bits[0], 1)]
    lo_n = (lam + 1) // 2
    H = -(-N // (1 << lo_n))
    cc = N - (H - 1) * (1 << lo_n)
    lo = build_pdec(c, bits[:lo_n], 1 << lo_n)
    hi = build_pdec(c, bits[lo_n:], H)
    out = []
    for v in range(N):
        h, l = v >> lo_n, v & ((1 << lo_n) - 1)
        if cc == 1 and h == H - 1:
            out.append(hi[h])
        elif H == 2 and h == 0 and l >= cc:
            out.append(lo[l])
        else:
            (u, pu), (x, px) = lo[l], hi[h]
            out.append((c.gate(1 << (2 * pu + px), u, x), 1))
    return out


def PDec(lam, N):
    assert lam >= 1 and (1 << (lam - 1)) < N <= (1 << lam)
    if lam == 1:
        return 0
    lo = (lam + 1) // 2
    H = -(-N // (1 << lo))
    cc = N - (H - 1) * (1 << lo)
    return (N - (1 if cc == 1 else 0) - ((1 << lo) - cc if H == 2 else 0)
            + PDec(lam - lo, H) + PDec(lo, 1 << lo))


def Dec(k):
    return 0 if k == 1 else (1 << k) + Dec((k + 1) // 2) + Dec(k // 2)


def lam_b(K1):
    return max(1, (K1 - 1).bit_length())


def build_query(K1, w=W):
    """Query circuit: inputs the index (ell = ceil(log2(K1 w)) wires, LSB first) and K1 coins s.
    Outputs q_1 = s (coin wires, no gates) and q_2[b'] = s[b'] XOR e_{b'}(b), b = i >> log2(w)."""
    om = w.bit_length() - 1
    assert w == 1 << om and K1 >= 2
    c = Circuit()
    ell = max(1, (K1 * w - 1).bit_length())
    idx = [c.input() for _ in range(ell)]
    s = [c.input() for _ in range(K1)]
    e = build_pdec(c, idx[om:om + lam_b(K1)], K1)
    q2 = []
    for sb, (u, pu) in zip(s, e):
        q2.append(c.gate(0b0110 if pu else 0b1001, sb, u))    # s XOR e  (XNOR when e is a negated literal)
    return c, idx, s, list(s), q2


def GQ(K1):
    return K1 + PDec(lam_b(K1), K1)


LAM_S = 8


def sel_ok(w, lam):
    return 2 <= lam and (1 << lam) < w


def build_reconstruct(K1, w=W, lam=LAM_S):
    """Reconstruction circuit: inputs a_1, a_2 (w wires each) and the index (ell wires).  row = a_1 XOR a_2
    (w gates); output row[a], a = i mod w, by the split-download selector on the w row wires: decoder L on the
    low lam bits of a, AND-OR over each run of 2^lam row wires, multiplexer tree over the R = w / 2^lam run values
    indexed by the remaining bits of a."""
    om = w.bit_length() - 1
    assert w == 1 << om and sel_ok(w, lam)
    c = Circuit()
    a1 = [c.input() for _ in range(w)]
    a2 = [c.input() for _ in range(w)]
    ell = max(1, (K1 * w - 1).bit_length())
    idx = [c.input() for _ in range(ell)]
    row = [c.XOR(u, v) for u, v in zip(a1, a2)]
    L = [u for (u, _) in build_decoder(c, idx[:lam])]
    z = []
    for r in range(w >> lam):
        acc = None
        for b in range(1 << lam):
            term = c.AND(L[b], row[(r << lam) + b])
            acc = term if acc is None else c.OR(acc, term)
        z.append(acc)
    out = build_mux_tree(c, z, idx[lam:om])
    return c, a1, a2, idx, out


def GR(w=W, lam=LAM_S):
    R = w >> lam
    return w + Dec(lam) + R * ((1 << (lam + 1)) - 1) + 3 * (R - 1)


# ----------------------------------------------------------------------------- points
N_GRID = 10 ** 9
Z_PARAMS = [(t, -(-N_GRID // (t * W))) for t in (1, 2, 3)]


def point_id(p):
    return "bimz_t%d_G%d" % (p["params"]["t"], p["params"]["G"])


def native_points():
    return [z_point(t, G) for t, G in Z_PARAMS]


# ----------------------------------------------------------------------------- explicit answer / preprocessing
# ============================================================================= scheme Z_t (shared zero block)
def z_addr_count(t, g):
    """Gates of the address subcircuit of group g (closed form, see build_addr):
    0 for t = 1 or g = 0;  otherwise (t - 1) + popcount(g mod 2^t) + nb(g), where nb(g) = 1 iff some position
    j >= t has bit_{j-t}(g) = 0 and bit_j(g) = 1."""
    if t == 1 or g == 0:
        return 0
    width = ((1 << t) * g + (1 << t) - 1).bit_length()
    nb = int(any(((g >> (j - t)) & 1) == 0 and ((g >> j) & 1) == 1 for j in range(t, width)))
    return (t - 1) + bin(g % (1 << t)).count("1") + nb


def build_addr(c, T, t, g):
    """Read address of group g from its t query bits T (wires, bit j <-> position j of the group).
    Layout: block 0 is the zero block; record T >= 1 of group g is block (2^t - 1) g + T.
    t = 1: base 0, offset = (g + 1) * T_0, i.e. the wire T_0 at the 1-positions of g + 1 (no gates).
    t >= 2: base -g; offset = 2^t g + T if T != 0 and g if T = 0, built from nz = T_0 OR ... OR T_{t-1}
      (a chain of t - 1 ORs):  offset bit j < t:  T_j if bit_j(g) = 0, else T_j OR NOT nz (one gate);
      bit j >= t:  the constant bit_j(g) if bit_{j-t}(g) = bit_j(g), nz if (1, 0), NOT nz if (0, 1) (one NOT gate,
      shared; it feeds read addresses only).  Address = base + offset.
    Returns (base, offset wires, least significant first)."""
    if t == 1:
        v = g + 1
        return 0, [T[0] if (v >> j) & 1 else ZERO for j in range(v.bit_length())]
    if g == 0:
        return 0, list(T)
    nz = T[0]
    for j in range(1, t):
        nz = c.OR(nz, T[j])
    width = ((1 << t) * g + (1 << t) - 1).bit_length()
    off = []
    nnz = None
    for j in range(width):
        if j < t:
            off.append(T[j] if not (g >> j) & 1 else c.gate(0b1101, T[j], nz))     # T_j OR NOT nz
        else:
            hi, lo = (g >> (j - t)) & 1, (g >> j) & 1      # value when T != 0, value when T = 0
            if hi == lo:
                off.append(ONE if hi else ZERO)
            elif hi:
                off.append(nz)
            else:
                if nnz is None:
                    nnz = c.NOT(nz)
                off.append(nnz)
    return -g, off


def z_layout_blocks(t, G):
    return 1 + ((1 << t) - 1) * G


def build_answer_z(t, G, w):
    """Answer circuit of Z_t: inputs q (K1 = G t wires) and the G read outputs; read g has the address of
    build_addr on q[g t .. g t + t - 1]; output a = XOR_g read_g (a chain of G - 1 bitwise XORs).
    Returns (circuit, q wires, reads = [(base, offset wires, w output wires)], outputs, address wires)."""
    c = Circuit()
    q = [c.input() for _ in range(G * t)]
    reads, addr_wires = [], []
    for g in range(G):
        base, off = build_addr(c, q[g * t:(g + 1) * t], t, g)
        outs = [c.input() for _ in range(w)]
        reads.append((base, off, outs))
        addr_wires += [u for u in off if u >= 0]
    acc = reads[0][2]
    for g in range(1, G):
        acc = [c.XOR(u, v) for u, v in zip(acc, reads[g][2])]
    return c, q, reads, acc, addr_wires


def z_GA(t, G, w=W):
    return (G - 1) * w + sum(z_addr_count(t, g) for g in range(G))


def build_preprocess_z(t, G, w):
    """Preprocessing of Z_t: inputs x (K1 w wires); output the S = (1 + (2^t - 1) G) w stored bits: block 0 = ZERO,
    block (2^t - 1) g + T (1 <= T < 2^t) = X_g(T): the row wire for |T| = 1, X_g(T - {max T}) XOR row otherwise."""
    c = Circuit()
    K1 = G * t
    x = [c.input() for _ in range(K1 * w)]
    ds = [ZERO] * w
    for g in range(G):
        X = {0: [ZERO] * w}
        for T in range(1, 1 << t):
            j = T.bit_length() - 1
            row = x[(g * t + j) * w:(g * t + j + 1) * w]
            X[T] = [c.XOR(u, v) for u, v in zip(X[T ^ (1 << j)], row)]
            ds += X[T]
    return c, x, ds


def z_point(t, G, w=W):
    """Scheme Z_t with G groups (K1 = G t rows, n0 = K1 w)."""
    assert t >= 1 and G >= 2
    K1 = G * t
    srv = dict(S=z_layout_blocks(t, G) * w, R=G, B=G, U=G * w, GA=z_GA(t, G, w),
               GP=G * w * ((1 << t) - t - 1), Cq=K1, Ca=w)
    return dict(family="bimz", params=dict(t=t, G=G), n0=K1 * w, servers=[dict(srv), dict(srv)],
                GQ=GQ(K1), GR=GR(w), kc="perfect", kp="perfect")


# ----------------------------------------------------------------------------- exact single-gate scan
def removable_gates(c, cols, outs, mask, not_outputs_ok=False):
    """Gates (reachable from outs) for which some replacement 0, 1, a, NOT a, b, NOT b leaves every output column
    unchanged over the executions given by cols, or whose column equals that of another reachable or input wire
    that is not its descendant, or its complement."""
    import heapq
    outw = sorted({o for o in outs if o >= 0})
    reach = c.reachable(outw)
    order = sorted(reach)
    val = {ZERO: 0, ONE: mask}
    val.update(cols)
    for v in order:
        nd = c.nodes[v]
        if nd[0] == "g":
            val[v] = eval_table(nd[1], val[nd[2]], val[nd[3]], mask)
        elif nd[0] == "not":
            val[v] = ~val[nd[1]] & mask
    cons = {}
    for v in order:
        nd = c.nodes[v]
        for u in (nd[2:] if nd[0] == "g" else nd[1:] if nd[0] == "not" else ()):
            cons.setdefault(u, []).append(v)
    outset = set(outw)
    colpos = {}
    for v in sorted(set(order) | set(cols)):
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
            nd = c.nodes[y]
            if nd[0] == "g":
                x = eval_table(nd[1], new.get(nd[2], val[nd[2]]), new.get(nd[3], val[nd[3]]), mask)
            else:
                x = ~new.get(nd[1], val[nd[1]]) & mask
            if x != val[y]:
                if y in outset:
                    return False
                new[y] = x
                for z in cons.get(y, ()):
                    heapq.heappush(heap, z)
        return True

    bad = []
    for g in order:
        nd = c.nodes[g]
        if nd[0] == "in":
            continue
        if nd[0] == "not":
            # admitted only when allowed and the NOT is a direct output with no gate consumer (it feeds a read
            # address); rules section 5 kind 3 exempts such NOT gates
            if not (not_outputs_ok and g in outset and not cons.get(g)):
                bad.append(g)
            continue
        a, b = val[nd[2]], val[nd[3]]
        if any(unchanged(g, r) for r in (0, mask, a, ~a & mask, b, ~b & mask)):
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


def _lit_col(val, lit, mask):
    u, p = lit
    return val[u] if p else ~val[u] & mask


# ----------------------------------------------------------------------------- tests
def pdec_test(N):
    """The partial decoder on every valid input v < N: e_v exact, count PDec, no removable gate."""
    lam = max(1, (N - 1).bit_length())
    c = Circuit()
    bits = [c.input() for _ in range(lam)]
    e = build_pdec(c, bits, N)
    mask = (1 << N) - 1
    cols = {u: sum(1 << v for v in range(N) if (v >> k) & 1) for k, u in enumerate(bits)}
    outs = [u for u, _ in e]
    _, val = evaluate_sliced(c, cols, outs, mask)
    for v, lit in enumerate(e):
        assert _lit_col(val, lit, mask) == 1 << v, ("pdec value", N, v)
    assert c.size(outs) == PDec(lam, N), ("pdec count", N, c.size(outs), PDec(lam, N))
    assert not removable_gates(c, cols, outs, mask), ("pdec removable", N)
    return N


def query_test(K1, w):
    """The query circuit on every valid index i < K1 w and every coin string s in {0,1}^K1."""
    c, idx, s, q1, q2 = build_query(K1, w)
    n0 = K1 * w
    nc = 1 << K1
    E = n0 * nc
    mask = (1 << E) - 1
    blk = (1 << nc) - 1
    cols = {}
    for k, u in enumerate(idx):
        cols[u] = sum(blk << (i * nc) for i in range(n0) if (i >> k) & 1)
    for k, u in enumerate(s):
        pat = sum(1 << v for v in range(nc) if (v >> k) & 1)
        cols[u] = pat * (mask // blk)
    _, val = evaluate_sliced(c, cols, q2, mask)
    om = w.bit_length() - 1
    for k in range(K1):
        sel = sum(blk << (i * nc) for i in range(n0) if (i >> om) == k)
        assert val[q2[k]] == cols[s[k]] ^ sel, ("q2", K1, w, k)
    assert c.size(q2) == GQ(K1), ("GQ", K1, w)
    assert not removable_gates(c, cols, q2, mask), ("query removable", K1, w)
    return E


def reconstruct_test(K1, w, lam, exhaustive):
    """The reconstruction circuit: count G_R, output (a_1 XOR a_2)[i mod w] for every valid index i; on every
    answer pair if exhaustive (then also the removable-gate scan), else on structured and pseudo-random pairs."""
    c, a1, a2, idx, out = build_reconstruct(K1, w, lam)
    assert c.size([out]) == GR(w, lam), ("GR", K1, w, lam, c.size([out]), GR(w, lam))
    n0 = K1 * w
    if exhaustive:
        na = 1 << (2 * w)
        E = n0 * na
        mask = (1 << E) - 1
        blk = (1 << na) - 1
        cols = {}
        for k, u in enumerate(a1 + a2):
            cols[u] = sum(1 << v for v in range(na) if (v >> k) & 1) * (mask // blk)
        for k, u in enumerate(idx):
            cols[u] = sum(blk << (i * na) for i in range(n0) if (i >> k) & 1)
        (got,), _ = evaluate_sliced(c, cols, [out], mask)
        want = 0
        for i in range(n0):
            a = i % w
            want |= ((cols[a1[a]] ^ cols[a2[a]]) & (blk << (i * na)))
        assert got == want, ("reconstruct", K1, w, lam)
        assert not removable_gates(c, cols, [out], mask), ("reconstruct removable", K1, w, lam)
        return E
    pats = []
    seed = 12345
    for k in range(2 * w + 2):
        pats.append(((1 << k) if k < 2 * w else (0 if k == 2 * w else (1 << (2 * w)) - 1)))
    for _ in range(16):
        seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        pats.append(seed >> (64 - 2 * w) if 2 * w <= 64 else seed)
    npat = len(pats)
    mask = (1 << npat) - 1
    cnt = 0
    for i in range(n0):
        cols = {u: sum(((pv >> k) & 1) << m for m, pv in enumerate(pats)) for k, u in enumerate(a1 + a2)}
        for k, u in enumerate(idx):
            cols[u] = mask if (i >> k) & 1 else 0
        (got,), _ = evaluate_sliced(c, cols, [out], mask)
        a = i % w
        assert got == cols[a1[a]] ^ cols[a2[a]], ("reconstruct pattern", K1, w, lam, i)
        cnt += npat
    return cnt


def z_protocol_test(t, G, w, lam):
    """The whole protocol of Z_t at block width w: preprocessing circuit, query circuit, reads at the addresses
    computed by the answer circuit (checked to lie in [0, S/w) and, when all T_g != 0, to be pairwise distinct),
    answer circuit, reconstruction circuit; every index i < n0 and every coin string, over the databases 0, 1^n0,
    every unit vector and 4 pseudo-random databases (bit-sliced over databases)."""
    K1 = G * t
    n0 = K1 * w
    dbs = [0, (1 << n0) - 1] + [1 << u for u in range(n0)]
    seed = 987654321
    for _ in range(4):
        v = 0
        for u in range(n0):
            seed = (seed * 6364136223846793005 + 1442695040888963407) % (1 << 64)
            v |= (seed >> 63) << u
        dbs.append(v)
    nd = len(dbs)
    dm = (1 << nd) - 1
    xcol = [sum(((db >> u) & 1) << k for k, db in enumerate(dbs)) for u in range(n0)]
    pc, px, pds = build_preprocess_z(t, G, w)
    pt = z_point(t, G, w)["servers"][0]
    assert pc.size([u for u in pds if u >= 0]) == pt["GP"], "G_P"
    assert len(pds) == pt["S"], "S"
    _, pv = evaluate_sliced(pc, dict(zip(px, xcol)), [], dm)
    ds = [pv[u] if u >= 0 else 0 for u in pds]
    nblk = len(pds) // w
    ac, aq, reads, aout, awires = build_answer_z(t, G, w)
    assert ac.size(aout + awires) == pt["GA"], ("G_A", ac.size(aout + awires), pt["GA"])
    assert len(reads) == pt["R"]
    qc, qidx, qs, q1w, q2w = build_query(K1, w)
    rc, ra1, ra2, ridx, rout = build_reconstruct(K1, w, lam)
    ex = 0
    for i in range(n0):
        icol = {u: (1 if (i >> k) & 1 else 0) for k, u in enumerate(qidx)}
        for sv in range(1 << K1):
            qcols = dict(icol)
            qcols.update({u: (sv >> k) & 1 for k, u in enumerate(qs)})
            _, qv = evaluate_sliced(qc, qcols, [], 1)
            answers = []
            for qw in (q1w, q2w):
                q = [qv[u] for u in qw]
                cols = {u: (dm if q[b] else 0) for b, u in enumerate(aq)}
                for base, off, outs in reads:
                    for u in outs:
                        cols[u] = 0
                _, av = evaluate_sliced(ac, cols, [], dm)          # addresses depend on q only
                addrs = []
                for base, off, outs in reads:
                    o = sum(((1 if u == ONE else 0 if u == ZERO else (av[u] & 1)) << j) for j, u in enumerate(off))
                    addrs.append(base + o)
                assert all(0 <= a_ < nblk for a_ in addrs), "address range"
                Ts = [sum(q[g * t + j] << j for j in range(t)) for g in range(G)]
                for g, a_ in enumerate(addrs):
                    assert a_ == (0 if Ts[g] == 0 else ((1 << t) - 1) * g + Ts[g]), "address value"
                nzs = [a_ for g, a_ in enumerate(addrs) if Ts[g]]
                assert len(set(nzs)) == len(nzs), "distinct addresses"
                for (base, off, outs), a_ in zip(reads, addrs):
                    cols.update({u: ds[a_ * w + k] for k, u in enumerate(outs)})
                outv, _ = evaluate_sliced(ac, cols, aout, dm)
                answers.append(outv)
            rcols = dict(zip(ra1, answers[0]))
            rcols.update(zip(ra2, answers[1]))
            rcols.update({u: (dm if (i >> k) & 1 else 0) for k, u in enumerate(ridx)})
            (got,), _ = evaluate_sliced(rc, rcols, [rout], dm)
            assert got == xcol[i], ("protocol", t, G, w, i, sv)
            ex += nd
    return ex


def z_addr_test(t, G):
    """Every group's address subcircuit on every T in {0,1}^t: address = 0 if T = 0 else (2^t - 1) g + T, gate
    count z_addr_count(t, g), and the exact single-gate scan with the offset bits as outputs (a NOT gate is admitted
    only as a direct output, i.e. feeding a read address; rules section 5 kind 3) finds nothing.  Returns the
    number of (group, T) evaluations."""
    E = 1 << t
    mask = (1 << E) - 1
    n = 0
    for g in range(G):
        c = Circuit()
        T = [c.input() for _ in range(t)]
        base, off = build_addr(c, T, t, g)
        outs = [u for u in off if u >= 0]
        assert c.size(outs) == z_addr_count(t, g), ("addr count", t, g)
        cols = {u: sum(1 << v for v in range(E) if (v >> j) & 1) for j, u in enumerate(T)}
        _, val = evaluate_sliced(c, cols, outs, mask)
        for v in range(E):
            o = sum(((1 if u == ONE else 0 if u == ZERO else (val[u] >> v) & 1) << j) for j, u in enumerate(off))
            assert base + o == (0 if v == 0 else ((1 << t) - 1) * g + v), ("addr", t, g, v)
        assert not removable_gates(c, cols, outs, mask, not_outputs_ok=True), ("addr removable", t, g)
        n += E
    return n


Z_PROTOCOL_CASES = [(1, 2, 8, 2), (1, 3, 8, 2), (1, 5, 8, 2), (2, 2, 8, 2), (2, 3, 8, 2), (3, 2, 8, 2), (2, 4, 8, 2),
                    (1, 3, 16, 3), (4, 2, 8, 2)]
Z_ADDR_CASES = [(t, 512) for t in (1, 2, 3, 4, 5, 6)]


RECON_WITNESS = [(2, 16, 2), (2, 32, 3), (2, 64, 3), (2, 128, 4), (2, 256, 4), (2, 512, 5), (2, 512, 8)]


def reconstruct_witness_test(K1, w, lam):
    """The reconstruction circuit on structured witness executions: for every a < w (index i = a), the rows
    y = a_1 XOR a_2 in {0, 1^w, e_a, 1^w XOR e_a, e_a XOR e_{a XOR 1}} and y = e_{a XOR 2^k} for every k < log2 w,
    each with a_1 in {0, e_a, 1^w}; output = y_a on all of them, and the removable-gate scan finds nothing (a
    refutation on a subset of the valid executions is a refutation)."""
    c, a1, a2, idx, out = build_reconstruct(K1, w, lam)
    om = w.bit_length() - 1
    full = (1 << w) - 1
    ex = []
    for a in range(w):
        ys = [0, full, 1 << a, full ^ (1 << a), (1 << a) | (1 << (a ^ 1))] + [1 << (a ^ (1 << k)) for k in range(om)]
        for y in ys:
            for x1 in (0, 1 << a, full):
                ex.append((a, x1, x1 ^ y))
    E = len(ex)
    mask = (1 << E) - 1
    cols = {}
    for k, u in enumerate(a1):
        cols[u] = sum(((e[1] >> k) & 1) << t for t, e in enumerate(ex))
    for k, u in enumerate(a2):
        cols[u] = sum(((e[2] >> k) & 1) << t for t, e in enumerate(ex))
    for k, u in enumerate(idx):
        cols[u] = sum(((e[0] >> k) & 1) << t for t, e in enumerate(ex))
    (got,), _ = evaluate_sliced(c, cols, [out], mask)
    want = sum((((e[1] ^ e[2]) >> e[0]) & 1) << t for t, e in enumerate(ex))
    assert got == want, ("reconstruct witness", K1, w, lam)
    assert c.size([out]) == GR(w, lam)
    assert not removable_gates(c, cols, [out], mask), ("reconstruct removable (witness)", K1, w, lam)
    return E


PDEC_CASES = list(range(2, 257)) + [1000, 1025, 2049, 4097]
QUERY_CASES = [(K1, 8) for K1 in range(2, 10)] + [(K1, 16) for K1 in (2, 3, 5)]
RECON_EXHAUSTIVE = [(2, 8, 2)]
RECON_PATTERN = [(2, 16, 2), (3, 16, 3), (2, 32, 2), (2, 32, 4), (2, 64, 3)]


def small_case_test():
    rep = {}
    rep["pdec_cases"] = sum(1 for N in PDEC_CASES if pdec_test(N))
    rep["query_executions"] = sum(query_test(K1, w) for K1, w in QUERY_CASES)
    rep["reconstruct_exhaustive_executions"] = sum(reconstruct_test(K1, w, lam, True)
                                                   for K1, w, lam in RECON_EXHAUSTIVE)
    rep["reconstruct_pattern_executions"] = sum(reconstruct_test(K1, w, lam, False)
                                                for K1, w, lam in RECON_PATTERN)
    rep["reconstruct_witness_executions"] = sum(reconstruct_witness_test(*cs) for cs in RECON_WITNESS)
    rep["protocol_executions"] = sum(z_protocol_test(*cs) for cs in Z_PROTOCOL_CASES)
    rep["address_evaluations"] = sum(z_addr_test(*cs) for cs in Z_ADDR_CASES)
    return rep


def listed_circuits():
    """At every listed point: the query circuit (K1 = G t rows) and the reconstruction circuit (w = 32768,
    lam_s = 8) are built and their gate counts equal G_Q and G_R; the partial decoder of every listed K1 is checked
    on every valid input with the removable-gate scan (pdec_test); every group's address subcircuit is checked on
    every T (z_addr_test: address values, count, exact scan)."""
    out = []
    for t, G in Z_PARAMS:
        K1 = t * G
        c, idx, s, q1, q2 = build_query(K1)
        assert c.size(q2) == GQ(K1), ("listed GQ", K1)
        pdec_test(K1)
        ev = z_addr_test(t, G)
        out.append({"t": t, "G": G, "K1": K1, "GQ": GQ(K1), "PDec": PDec(lam_b(K1), K1), "address_evaluations": ev,
                    "address_gates": sum(z_addr_count(t, g) for g in range(G))})
    c, a1, a2, idx, o = build_reconstruct(Z_PARAMS[0][0] * Z_PARAMS[0][1])
    assert c.size([o]) == GR(), "listed GR"
    return {"points": out, "GR": GR()}


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(json.dumps({"mode": mode, "passed": True, "checked": small_case_test()}))
    elif mode == "listed_circuits":
        print(json.dumps({"mode": mode, "passed": True, "checked": listed_circuits()}))
    elif mode == "size":
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": point_id(p), "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        print(json.dumps({"mode": "size", "k": int(req.get("k", 9)), "count": len(out), "pts": out}))
    else:
        raise ValueError("unknown mode: %r" % mode)


if __name__ == "__main__":
    _yukon_entrypoint()
