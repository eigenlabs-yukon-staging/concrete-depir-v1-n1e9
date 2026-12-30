"""Cost script: split full download (each server stores one half of x and returns it whole).

rules.md revision 6.4.  Standard library only, exact integers, deterministic.

Parameters: integers n0 (database bits) and lam (low index bits used by the client's selector), with
    lam >= 2,   n0 > 2^lam,   rho := n0 - (R - 1) * 2^lam >= 2,   where R := ceil(n0 / 2^lam).

Per server (w = 32768):
    server 1: S = ceil(n0/2),  server 2: S = floor(n0/2)
    R_j = B_j = ceil(S_j / w),  U_j = S_j,  G_A,j = 0,  G_P,j = 0,  C_q,j = 0,  C_a,j = S_j
Client:
    G_Q = 0
    G_R = Dec(lam) + (R - 1) * (2^(lam+1) - 1) + (2 rho - 1) + 3 (R - 1)
    Dec(1) = 0,  Dec(k) = 2^k + Dec(ceil(k/2)) + Dec(floor(k/2))   (k >= 2)
Errors: perfect correctness, perfect privacy.

G_R is a closed form.  build_select() constructs the reconstruction circuit gate by gate with a folding /
merging builder (same semantics as checkers/reference_circuits.py), and small_case_test() checks, at small
parameters, (a) that the built circuit has exactly G_R gates, (b) that it outputs x_i for EVERY valid index
i < n0 and EVERY database x in {0,1}^n0, and (c) that no gate is removable by the single-gate replacements
{0, 1, a, ~a, b, ~b} of rules.md section 5 kind 3 (exhaustively, over all valid executions), and that the
circuit contains no NOT gate.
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


def params_ok(n0, lam):
    if lam < 2 or n0 <= (1 << lam):
        return False
    R = -(-n0 // (1 << lam))
    rho = n0 - (R - 1) * (1 << lam)
    return rho >= 2


def build_select(n0, lam):
    """Client reconstruction: from x = a_1 || a_2 (n0 wires) and the index (ell wires) output x_i.

    i = h * 2^lam + l.  L_b = [l = b] by the decoder; row value z_a = OR_{b} (L_b AND x[a 2^lam + b]) over the
    b with a 2^lam + b < n0 (an OR chain); output = mux tree over z_0 .. z_{R-1} indexed by h.
    """
    assert params_ok(n0, lam)
    c = Circuit()
    x = [c.input() for _ in range(n0)]
    ell = max(1, (n0 - 1).bit_length())
    idx = [c.input() for _ in range(ell)]
    L = [u for (u, _) in build_decoder(c, idx[:lam])]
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
    out = build_mux_tree(c, z, idx[lam:])
    return c, x, idx, out


# ----------------------------------------------------------------------------- closed forms
def Dec(k):
    return 0 if k == 1 else (1 << k) + Dec((k + 1) // 2) + Dec(k // 2)


def GR(n0, lam):
    R = -(-n0 // (1 << lam))
    rho = n0 - (R - 1) * (1 << lam)
    return Dec(lam) + (R - 1) * ((1 << (lam + 1)) - 1) + (2 * rho - 1) + 3 * (R - 1)


def point(n0, lam):
    assert params_ok(n0, lam)
    servers = []
    for S in ((n0 + 1) // 2, n0 // 2):
        Rj = -(-S // W)
        servers.append(dict(S=S, R=Rj, B=Rj, U=S, GA=0, GP=0, Cq=0, Ca=S))
    return dict(family="split-download", params=dict(n0=n0, lam=lam), n0=n0, servers=servers,
                GQ=0, GR=GR(n0, lam), kc="perfect", kp="perfect")


PARAMS = [(10 ** 9, 15)]


def native_points():
    return [point(n0, lam) for n0, lam in PARAMS]


# ----------------------------------------------------------------------------- small-case test
SMALL_CASES = [(n0, lam) for lam in (2, 3) for n0 in range((1 << lam) + 1, 15) if params_ok(n0, lam)] + [(18, 4)]
# larger cases: every index i < n0 against the databases 0, 1^n0, e_i, NOT e_i and 8 pseudo-random databases
PATTERN_CASES = [(n0, lam) for lam in range(4, 8) for n0 in ((1 << lam) + 2, (1 << lam) * 3 - 1, (1 << lam) * 5)
                 if params_ok(n0, lam)]


def _exhaustive(n0, lam, odc=True):
    """Every database x in {0,1}^n0 and every index i < n0 (bit-sliced over (i, x))."""
    c, x, idx, out = build_select(n0, lam)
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
    (got,), val = evaluate_sliced(c, cols, [out], mask)
    assert got == expect, ("wrong output", n0, lam)
    reach = c.reachable([out])
    gates = [v for v in reach if c.nodes[v][0] != "in"]
    assert all(c.nodes[v][0] == "g" for v in gates), "unexpected NOT gate"
    assert len(gates) == GR(n0, lam), ("count", n0, lam, len(gates), GR(n0, lam))
    removable = []
    if odc:
        for g in gates:
            _, a, b = c.nodes[g][1:]
            for rep in (0, mask, val[a], ~val[a] & mask, val[b], ~val[b] & mask):
                (o2,), _ = evaluate_sliced(c, cols, [out], mask, override={g: rep})
                if o2 == got:
                    removable.append(g)
                    break
    assert not removable, ("removable gates", n0, lam, removable)
    return n0 * nx


def _patterns(n0, lam):
    c, x, idx, out = build_select(n0, lam)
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
        (got,), _ = evaluate_sliced(c, cols, [out], mask)
        assert got == cols[x[i]], ("pattern check", n0, lam, i)
        checks += nd
    return checks


def small_case_test(verbose=False):
    checked = 0
    for n0, lam in SMALL_CASES:
        checked += _exhaustive(n0, lam)
    pattern_checks = 0
    for n0, lam in PATTERN_CASES:
        pattern_checks += _patterns(n0, lam)
    # gate count of the built circuit against the closed form on a wider range (no exhaustive evaluation)
    counted = 0
    for lam in range(2, 9):
        for n0 in list(range((1 << lam) + 1, (1 << lam) * 6 + 3)) + [(1 << lam) * 37 + 5]:
            if params_ok(n0, lam):
                c, x, idx, out = build_select(n0, lam)
                assert c.size([out]) == GR(n0, lam), (n0, lam)
                counted += 1
    for n0, lam in [(3 * (1 << 15) + 18944, 15), (2 * (1 << 15) + 2, 15)]:
        c, x, idx, out = build_select(n0, lam)
        assert c.size([out]) == GR(n0, lam), (n0, lam)
        counted += 1
    for n0, lam in PARAMS:
        assert params_ok(n0, lam)
    return {"exhaustive_cases": len(SMALL_CASES), "exhaustive_executions": checked,
            "pattern_cases": len(PATTERN_CASES), "pattern_executions": pattern_checks,
            "closed_form_count_checks": counted}


def _yukon_entrypoint():
    import json
    import sys
    raw = sys.stdin.read().strip()
    req = json.loads(raw) if raw else {"mode": "size", "k": 9}
    mode = req.get("mode")
    if mode == "small_case_test":
        print(json.dumps({"mode": "small_case_test", "passed": True, "checked": small_case_test()}))
    elif mode == "size":
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({
                "id": "sd_n%d_l%d" % (p["params"]["n0"], p["params"]["lam"]),
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p",
            })
        print(json.dumps({"mode": "size", "k": int(req.get("k", 9)), "count": len(out), "pts": out}))
    else:
        raise ValueError("unknown mode: %r" % mode)


if __name__ == "__main__":
    _yukon_entrypoint()
