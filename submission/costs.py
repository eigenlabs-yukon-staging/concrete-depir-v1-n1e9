"""Cost script: d independent cubic components at one orthogonal-array clique address (two-server PIR).

Standard library only, exact integers, deterministic. proof.md states the theorem and derives every count.
Modes (stdin JSON): {"mode": "size", "k": K} emits the native points used at n = 10^K with exact costs (G_Q and
G_R built gate by gate; S, B, R, U, G_A, G_P, C by the closed forms of proof.md section 3);
{"mode": "small_case_test", "k": K} runs the exhaustive small-instance tests and the branch-coverage table.
Sections: 1 compiler and rank circuit; 2 bypass pass; 3 netlists and the query circuit; 4 reference semantics;
5 server (array, preprocessing, answer fold) and reconstruction; 7 points, repairs, tests, entrypoint.
"""
from functools import cache
from itertools import combinations, product
from math import comb

BLOCK = 32768
SHAPES = ((21, 32, 23, 2), (17, 128, 8, 3), (14, 416, 4, 4), (13, 1216, 2, 5))
BRANCHES = {}


def hit(name):
    BRANCHES[name] = BRANCHES.get(name, 0) + 1


def base(wire):
    return wire if wire >= 0 else ~wire


# ------------------------------------------------------------------ bundled compiler (verbatim logic)
class Diagram:
    def __init__(self):
        self.nodes = [(-1, 0, 0)]
        self.index = {}
        self.memo = {}

    def node(self, level, low, high):
        if low == high:
            return low
        if low < 0:
            return ~self.node(level, ~low, ~high)
        key = level, low, high
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def children(self, wire, level):
        top, low, high = self.nodes[base(wire)]
        if top != level:
            return wire, wire
        return (low, high) if wire >= 0 else (~low, ~high)

    def gate(self, table, left, right):
        if left < 0:
            table = (table >> 2) | ((table & 3) << 2)
            left = ~left
        if right < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            right = ~right
        if left > right:
            table = (table & 9) | ((table & 2) << 1) | ((table & 4) >> 1)
            left, right = right, left
        if table & 1:
            return ~self.gate(table ^ 15, left, right)
        if left == 0 or left == right:
            return right if table >> (3 if left else 1) & 1 else 0
        if table in (0, 10, 12):
            return {0: 0, 10: right, 12: left}[table]
        key = table, left, right
        if key not in self.memo:
            level = max(self.nodes[left][0], self.nodes[right][0])
            first = self.children(left, level)
            second = self.children(right, level)
            low = self.gate(table, first[0], second[0])
            high = self.gate(table, first[1], second[1])
            self.memo[key] = self.node(level, low, high)
        return self.memo[key]


def threshold(circuit, bits, bound):
    if not bound:
        return -1
    if bound >= 1 << len(bits):
        return 0
    start = (bound & -bound).bit_length() - 1
    flag = bits[start]
    for offset in range(start + 1, len(bits)):
        flag = circuit.gate(8 if bound >> offset & 1 else 14, flag, bits[offset])
    return flag


class Circuit:
    def __init__(self, count):
        self.diagram = Diagram()
        self.count = count
        self.bits = tuple(range(1, (count - 1).bit_length() + 1))
        inputs = [self.diagram.node(pos, 0, -1) for pos in range(len(self.bits))]
        valid = ~threshold(self.diagram, inputs, count)
        self.functions = [0] + [self.diagram.gate(8, bit, valid) for bit in inputs]
        self.wires = {function: index for index, function in enumerate(self.functions)}
        self.nodes = [None] * len(self.functions)

    def gate(self, table, first, second):
        if first < 0:
            table = (table >> 2) | ((table & 3) << 2)
            first = ~first
        if second < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            second = ~second
        value = self.diagram.gate(table, self.functions[first], self.functions[second])
        target = base(value)
        if target not in self.wires:
            self.wires[target] = len(self.nodes)
            self.nodes.append((table ^ (15 if value < 0 else 0), first, second))
            self.functions.append(target)
        wire = self.wires[target]
        return ~wire if value < 0 else wire

    def size(self, outputs):
        stack = list(map(base, outputs))
        live = set()
        while stack:
            wire = stack.pop()
            if self.nodes[wire] and wire not in live:
                live.add(wire)
                stack.extend(self.nodes[wire][1:])
        return len(live)


def union(circuit, wires):
    bits = list(wires)
    while len(bits) > 1:
        bits = [circuit.gate(14, bits[pos], bits[pos + 1]) if pos + 1 < len(bits) else bits[pos]
                for pos in range(0, len(bits), 2)]
    return bits[0] if bits else 0


def select(circuit, flags, values, width):
    return [union(circuit, (flag for flag, value in zip(flags, values) if (value >> digit) & 1))
            for digit in range(width)]


def subtract(circuit, bits, other):
    result = []
    borrow = 0
    for first, second in zip(bits, other):
        half = circuit.gate(6, first, second)
        result.append(circuit.gate(6, half, borrow))
        low = circuit.gate(8, ~first, second)
        high = circuit.gate(8, ~half, borrow)
        borrow = circuit.gate(14, low, high)
    return result


def divide(circuit, bits, count, width):
    bounds = [pos * width for pos in range(count)]
    marks = [threshold(circuit, bits, bound) for bound in bounds] + [0]
    flags = [circuit.gate(8, left, ~right) for left, right in zip(marks, marks[1:])]
    starts = select(circuit, flags, bounds, (width - 1).bit_length())
    return flags, subtract(circuit, bits, starts)


def rank_build(groups, count, copies):
    """The rank circuit: component flags, role-0/1/2 block flags, degree-3/2/1 position flags."""
    total = comb(groups, 3)
    circuit = Circuit(total * count ** 3 * copies)
    components, index = divide(circuit, circuit.bits, copies, total * count ** 3)
    parts = dict(components=list(components), blocks=[], positions=[])
    for role in range(3):
        flags, index = divide(circuit, index, count, total * count ** (2 - role))
        parts['blocks'].append(list(flags))
    for degree in (3, 2, 1):
        width = groups + degree - 3
        bounds = [comb(pos, degree) for pos in range(degree - 1, width)]
        marks = [threshold(circuit, index, bound) for bound in bounds] + [0]
        flags = [circuit.gate(8, left, ~right) for left, right in zip(marks, marks[1:])]
        parts['positions'].append(list(flags))
        if degree > 1:
            digits = (comb(width - 1, degree - 1) - 1).bit_length()
            starts = select(circuit, flags, bounds, digits)
            index = subtract(circuit, index, starts)
    outputs = parts['components'] + sum(parts['blocks'], []) + sum(parts['positions'], [])
    return circuit, outputs, parts


# ------------------------------------------------------------------ bundled direct-consumer bypass pass
def mapped(wires, literal):
    return wires[literal] if literal >= 0 else ~wires[~literal]


def uses(nodes, outputs):
    terminal = set(map(base, outputs))
    active = set()
    consumers = {}
    stack = list(terminal)
    while stack:
        wire = stack.pop()
        if wire in active or not nodes[wire]:
            continue
        active.add(wire)
        table, left, right = nodes[wire]
        consumers.setdefault(left, []).append((wire, right, (table & 3) ^ (table >> 2)))
        consumers.setdefault(right, []).append(
            (wire, left, ((table ^ (table >> 1)) & 1) | (((table >> 1) ^ (table >> 2)) & 2)))
        stack.extend((left, right))
    return active, consumers


def substitute(nodes, available, consumers):
    edited = set()
    chosen = {}
    for wire, alternative in sorted(available.items()):
        targets = {target for target, other, condition in consumers.get(wire, [])}
        if wire in edited or targets & edited:
            continue
        for target in targets:
            table, left, right = nodes[target]
            if left == wire:
                left = base(alternative)
                if alternative < 0:
                    table = (table >> 2) | ((table & 3) << 2)
            else:
                assert right == wire
                right = base(alternative)
                if alternative < 0:
                    table = ((table & 10) >> 1) | ((table & 5) << 1)
            assert left and right and left != right
            nodes[target] = table, left, right
        chosen[wire] = alternative
        edited.update(targets | {wire})
    return chosen


def prune(circuit, outputs):
    """Direct-consumer bypass rounds (the native board circuit). Returns nodes, rounds."""
    nodes = circuit.nodes.copy()
    values = circuit.functions
    gate = circuit.diagram.gate
    roots = set(map(base, outputs))
    rounds = []

    def unchanged(target, wire, alternative):
        table, left, right = nodes[target]
        first = mapped(values, alternative if left == wire else left)
        second = mapped(values, alternative if right == wire else right)
        return gate(table, first, second) == values[target]

    while True:
        active, consumers = uses(nodes, outputs)
        available = {}
        for wire in sorted(active - roots):
            targets = consumers.get(wire, [])
            if any(condition == 3 for target, other, condition in targets):
                continue
            for candidate in (0, *nodes[wire][1:]):
                for alternative in (candidate, ~candidate):
                    if all(unchanged(target, wire, alternative) for target, other, condition in targets):
                        available[wire] = alternative
                        break
                if wire in available:
                    break
        chosen = substitute(nodes, available, consumers)
        if not chosen:
            break
        hit('rank bypass round applied')
        rounds.append(sorted(chosen.items()))
    for wire in active:
        table, left, right = nodes[wire]
        assert gate(table, mapped(values, left), mapped(values, right)) == values[wire]
    return nodes, rounds


# ------------------------------------------------------------------ netlist
class Net:
    def __init__(self):
        self.nodes = [None]
        self.names = {}

    def input(self, name):
        self.nodes.append(('in', name))
        self.names[name] = len(self.nodes) - 1
        return len(self.nodes) - 1

    def gate(self, table, a, b):
        if a < 0:
            table = (table >> 2) | ((table & 3) << 2)
            a = ~a
        if b < 0:
            table = ((table & 10) >> 1) | ((table & 5) << 1)
            b = ~b
        assert a > 0 and b > 0 and a != b, (a, b)
        self.nodes.append((table, a, b))
        return len(self.nodes) - 1

    def live(self, outputs):
        seen = set()
        stack = [base(o) for o in outputs]
        while stack:
            u = stack.pop()
            if u in seen:
                continue
            seen.add(u)
            nd = self.nodes[u]
            if nd[0] != 'in':
                stack.extend(nd[1:])
        return seen

    def size(self, outputs):
        return sum(1 for u in self.live(outputs) if self.nodes[u][0] != 'in')


def shape_numbers(shape):
    h, b, d, low_bits = shape
    p = b & -b
    a = b // p
    lb = p.bit_length() - 1
    l = 1 << low_bits
    z = p // l
    return dict(h=h, b=b, d=d, p=p, a=a, lb=lb, low_bits=low_bits, l=l, z=z, v=a * z, m=h * b,
                N=comb(h, 3), rcount=d * comb(h, 3) * a ** 3, n0=d * comb(h, 3) * b ** 3)


def query_closed_form(shape, I):
    q = shape_numbers(shape)
    l, z, v, a, h, m = q['l'], q['z'], q['v'], q['a'], q['h'], q['m']
    return I + 3 * (2 * l + 2 * z - 8 + (v if a > 1 else 0)) + 2 * l + (5 * h - 14) * (l + v) + 2 * m


def roles_of(h, g):
    return [r for r, ok in enumerate((g <= h - 3, 1 <= g <= h - 2, g >= 2)) if ok]


@cache
def native_rank(shape):
    h, b, d, low_bits = shape
    q = shape_numbers(shape)
    circuit, outputs, parts = rank_build(h, q['a'], d)
    before = circuit.size(outputs)
    nodes, rounds = prune(circuit, outputs)
    return dict(circuit=circuit, nodes=nodes, outputs=outputs, parts=parts, before=before, rounds=rounds)


def prefix_tree(net, bits):
    """All 2^k minterm tests of k bits (LSB first): signed first bit, two ANDs per prefix per level."""
    tests = [~bits[0], bits[0]]
    for j in range(1, len(bits)):
        nxt = [None] * (2 << j)
        for v, t in enumerate(tests):
            nxt[v] = net.gate(8, t, ~bits[j])
            nxt[v + (1 << j)] = net.gate(8, t, bits[j])
        tests = nxt
    return tests


def build_query(shape, repairs=()):
    """Whole client query circuit at `shape`.

    Inputs: index bits (3*lb offset bits, role 0 least significant, then the high rank bits), coins Y[m].
    Returns dict(net, index, coins, E, q2, comp, rank_live, I).
    `repairs`: iterable of (gate, literal) substitutions applied to the rank circuit (gate removed,
    consumers rewired to literal) before translation.
    """
    q = shape_numbers(shape)
    h, b, d, lb, low_bits = q['h'], q['b'], q['d'], q['lb'], q['low_bits']
    R = native_rank(shape)
    circuit, outputs, parts = R['circuit'], R['outputs'], R['parts']
    nodes = list(R['nodes'])
    for gate, literal in repairs:
        hit('rank repair substitution applied')
        assert nodes[gate] is not None and gate not in set(map(base, outputs))
        for u, nd in enumerate(nodes):
            if nd and u != gate and gate in nd[1:]:
                table, left, right = nd
                if left == gate:
                    left = base(literal)
                    if literal < 0:
                        table = (table >> 2) | ((table & 3) << 2)
                else:
                    right = base(literal)
                    if literal < 0:
                        table = ((table & 10) >> 1) | ((table & 5) << 1)
                nodes[u] = (table, left, right)
        assert gate not in set(map(base, outputs))
    net = Net()
    index = [net.input('x%d' % i) for i in range(3 * lb + len(circuit.bits))]
    high = index[3 * lb:]
    wire = {0: None}
    for pos, bit in enumerate(circuit.bits):
        wire[bit] = high[pos]
    active, _ = uses(nodes, outputs)

    def lit(w):
        if w < 0:
            return ~lit(~w)
        if w not in wire:
            table, left, right = nodes[w]
            wire[w] = net.gate(table, lit(left), lit(right))
        return wire[w]

    for w in sorted(active):
        lit(w)
    comp = [lit(w) for w in parts['components']]
    blocks = [[lit(w) for w in fl] for fl in parts['blocks']] if q['a'] > 1 else None
    pos = parts['positions']  # degree 3 (role 2), 2 (role 1), 1 (role 0)
    flag = {}
    for g in range(h):
        for r in roles_of(h, g):
            flag[g, r] = lit(pos[2 - r][g - r])
    rank_gates = len(net.nodes) - 1 - len(index)
    low_t, high_t = [], []
    for r in range(3):
        field = index[r * lb:(r + 1) * lb]
        low = prefix_tree(net, field[:low_bits])
        if lb - low_bits > 1:
            hit('middle digit: prefix tree')
            mid = prefix_tree(net, field[low_bits:])
        else:
            hit('middle digit: single signed bit')
            mid = [~field[low_bits], field[low_bits]]
        if q['a'] > 1:
            hit('block flags combined with middle tests (a > 1)')
            hi = [net.gate(8, blocks[r][blk], mid[md]) for blk in range(q['a']) for md in range(q['z'])]
        else:
            hit('block digits trivial (a = 1)')
            hi = list(mid)
        low_t.append(low)
        high_t.append(hi)
    E = []
    for g in range(h):
        rs = roles_of(h, g)
        hit('group with %d possible role%s' % (len(rs), '' if len(rs) == 1 else 's'))
        if len(rs) == 1:
            r = rs[0]
            L = [net.gate(8, flag[g, r], t) for t in low_t[r]]
            H = list(high_t[r])
        else:
            def guarded(tests_by_role, k):
                acc = None
                for r in rs:
                    term = net.gate(8, flag[g, r], tests_by_role[r][k])
                    acc = term if acc is None else net.gate(14, acc, term)
                return acc
            L = [guarded(low_t, i) for i in range(q['l'])]
            H = [guarded(high_t, j) for j in range(q['v'])]
        for j in range(q['v']):
            for i in range(q['l']):
                E.append(net.gate(8, H[j], L[i]))
    assert len(E) == q['m']
    coins = [net.input('y%d' % t) for t in range(q['m'])]
    q2 = [net.gate(6, y, e) for y, e in zip(coins, E)]
    total = net.size(comp + q2)
    rank_map = {v: k for k, v in wire.items() if v is not None and k > len(circuit.bits)}
    rank_live = sum(1 for u in net.live(comp + q2) if u in rank_map)
    return dict(net=net, index=index, coins=coins, E=E, q2=q2, comp=comp, total=total,
                rank_gates=rank_gates, numbers=q, rank_map=rank_map, rank_live=rank_live)


def net_replace(net, g, label):
    """Remove gate g: every consumer reads `label` (const:0/1, wire:w, not_wire:w) instead."""
    kind, arg = label.split(':')
    assert kind in ('wire', 'not_wire'), label   # constant replacements are folded by hand, not here
    w = int(arg)
    neg = kind == 'not_wire'
    for u, nd in enumerate(net.nodes):
        if nd is None or nd[0] == 'in' or g not in nd[1:]:
            continue
        table, a, b = nd
        if a == g:
            a = w
            if neg:
                table = (table >> 2) | ((table & 3) << 2)
        if b == g:
            b = w
            if neg:
                table = ((table & 10) >> 1) | ((table & 5) << 1)
        assert a != b
        net.nodes[u] = (table, a, b)


# ------------------------------------------------------------------ reference semantics
def colex_triples(h):
    return sorted(combinations(range(h), 3), key=lambda t: t[::-1])


def unrank(shape, x):
    """index -> (component, triple, letters per role)."""
    q = shape_numbers(shape)
    lb, a, p, N = q['lb'], q['a'], q['p'], q['N']
    offs = [(x >> (r * lb)) & (p - 1) for r in range(3)]
    R = x >> (3 * lb)
    comp, rest = divmod(R, N * a ** 3)
    blk = []
    for r in range(3):
        bl, rest = divmod(rest, N * a ** (2 - r))
        blk.append(bl)
    triple = colex_triples(q['h'])[rest]
    letters = [blk[r] * p + offs[r] for r in range(3)]
    return comp, triple, letters


def target_E(shape, x):
    q = shape_numbers(shape)
    comp, triple, letters = unrank(shape, x)
    return comp, {g * q['b'] + letters[r] for r, g in enumerate(triple)}


# ---------------------------------------------------------------------------------------------------------
# 5. Server and reconstruction
# ---------------------------------------------------------------------------------------------------------
POLYNOMIALS = {2: 3, 4: 7, 8: 11, 16: 19, 32: 37, 64: 67, 128: 131}


def is_prime(q):
    return q > 1 and all(q % k for k in range(2, int(q ** 0.5) + 1))


def gf_mul(x, y, q):
    poly = POLYNOMIALS[q]
    r = 0
    while y:
        if y & 1:
            r ^= x
        y >>= 1
        x <<= 1
        if x & q:
            x ^= poly
    return r


def factors(b):
    p = b & -b
    a = b // p
    return p, a




def array_kind(h, b):
    """Validate the factors of b for h columns and record which array construction applies."""
    p, a = factors(b)
    assert p == 1 or p in POLYNOMIALS
    assert a == 1 or is_prime(a)
    if p > 1:
        assert h <= p + 1
    if a > 1:
        assert h <= a + 1
    hit('array: power-of-two field only' if a == 1 else 'array: prime field only' if p == 1 else 'array: product of both')
    return p, a


def tiles(h, b):
    """List of tiles; tile = tuple of h letters (one per group). Lexicographic in (u, v), u = u_p + p u_a."""
    p, a = array_kind(h, b)

    def letter(g, u, v):
        up, ua = u % p, u // p
        vp, va = v % p, v // p
        if p > 1:
            lp = vp if g == p else up ^ gf_mul(g, vp, p)
        else:
            lp = 0
        if a > 1:
            la = va if g == a else (ua + g * va) % a
        else:
            la = 0
        return lp + p * la

    return [tuple(letter(g, u, v) for g in range(h)) for u in range(b) for v in range(b)]


def records(h, b, d):
    """Record ids: (component, triple of symbols (sorted), ) -> database bit position."""
    out = {}
    for c in range(d):
        for gs in combinations(range(h), 3):
            for ls in __import__('itertools').product(range(b), repeat=3):
                out[c, tuple(g * b + l for g, l in zip(gs, ls))] = len(out)
    return out


def server_closed_form(h, b, d, block=BLOCK):
    m = h * b
    T = b * b
    H = (1 << (h - 1)) - 1 - (h - 1) - comb(h - 1, 2)
    shared = sum((h - 1 - j) * ((1 << j) - 1 - j) for j in range(h))
    assert d * m <= block
    if h >= 3:
        hit('clique of two selected symbols is a raw record')
    if H > 0:
        hit('clique extended by its highest star')
    if shared > 0:
        hit('setup value shared (star swap)')
    return dict(S=(T * (1 << h) - 1) * block + d * m, B=T, R=T, U=T * d * m, GA=(T - 1) * d * m,
                GP=d * T * (2 * m * H - shared), Cq=m, Ca=d * m)


def recon_closed_form(h, b, d):
    m = h * b
    return d * (3 * m - 1) + d + (d - 1)


def build_preprocess(net, h, b, d, dbwires):
    """Gate-level preprocessing on a Net. dbwires: dict record-key -> input node.
    Returns rows[tile][key] = list of d*m literals (0 means constant-zero stored bit), and gate count.
    Clique(S) = Clique(S - top) xor Star(top, S - top); Star(top, L) = Star(top, L - maxL) xor raw(top, maxL);
    common gates (identical data support) are built once."""
    m = h * b
    tl = tiles(h, b)
    memo = {}

    def xor(x, y, support):
        key = frozenset(support)
        if key not in memo:
            memo[key] = net.gate(6, x, y)
        else:
            hit('setup value shared (star swap)')
        return memo[key]

    rows = []
    for T, letters in enumerate(tl):
        sym = [g * b + letters[g] for g in range(h)]
        table = [[0] * (d * m) for _ in range(1 << h)]
        for c in range(d):
            for t in range(m):
                gt = t // b
                active = [g for g in range(h) if g != gt]

                def raw(g1, g2):
                    return dbwires[c, tuple(sorted((t, sym[g1], sym[g2])))]

                star = {}
                clique = {}

                def get_star(top, L):
                    if len(L) == 1:
                        return raw(top, L[0]), {(top, L[0])}
                    k = (top, L)
                    if k not in star:
                        w0, s0 = get_star(top, L[:-1])
                        s = s0 | {(top, L[-1])}
                        sup = {tuple(sorted((t, sym[x], sym[y]))) for x, y in s}
                        star[k] = (xor(w0, raw(top, L[-1]), {(c,) + r for r in sup}), s)
                    return star[k]

                def get_clique(S):
                    if len(S) < 2:
                        return 0, set()
                    if len(S) == 2:
                        hit('clique of two selected symbols is a raw record')
                        return raw(S[0], S[1]), {(S[0], S[1])}
                    if S not in clique:
                        w0, s0 = get_clique(S[:-1])
                        w1, s1 = get_star(S[-1], S[:-1])
                        s = s0 | s1
                        sup = {tuple(sorted((t, sym[x], sym[y]))) for x, y in s}
                        hit('clique extended by its highest star')
                        clique[S] = (xor(w0, w1, {(c,) + r for r in sup}), s)
                    return clique[S]

                for key in range(1 << h):
                    S = tuple(g for g in active if key >> g & 1)
                    table[key][c * m + t] = get_clique(S)[0]
        rows.append((sym, table))
    return rows


def keys_of(sym, query_bits):
    return sum(query_bits[s] << g for g, s in enumerate(sym))


def build_answer(net, rows, readwires):
    """Answer fold: answer[k] = XOR over tiles (tile order) of read wire k. readwires[T] = list of d*m nodes."""
    L = len(readwires[0])
    out = []
    for k in range(L):
        acc = readwires[0][k]
        for T in range(1, len(readwires)):
            acc = net.gate(6, acc, readwires[T][k])
        out.append(acc)
    return out


def build_reconstruction(net, h, b, d, A1, A2, E, comp):
    """D = A1 xor A2; G = D and E; chain XOR per component in coordinate order; AND component flag;
    XOR over components in order."""
    m = h * b
    terms = []
    for c in range(d):
        acc = None
        for t in range(m):
            dlt = net.gate(6, A1[c * m + t], A2[c * m + t])
            gt = net.gate(8, dlt, E[t])
            acc = gt if acc is None else net.gate(6, acc, gt)
        terms.append(net.gate(8, acc, comp[c]))
    out = terms[0]
    for x in terms[1:]:
        out = net.gate(6, out, x)
    return out


# ------------------------------------------------------------------ definitions (reference semantics)
def honest_answer(h, b, d, db, query):
    """db: set of (component, sorted symbol triple) with bit 1. query: list of m bits.
    Answer bit (c, t) = sum over records {t,i,j} in db of q_i q_j (first partial derivative)."""
    m = h * b
    ans = [0] * (d * m)
    for c, (i, j, k) in db:
        if query[j] & query[k]:
            ans[c * m + i] ^= 1
        if query[i] & query[k]:
            ans[c * m + j] ^= 1
        if query[i] & query[j]:
            ans[c * m + k] ^= 1
    return ans


def reconstruct(h, b, d, A1, A2, E, comp):
    m = h * b
    out = 0
    for c in range(d):
        s = 0
        for t in range(m):
            s ^= (A1[c * m + t] ^ A2[c * m + t]) & E[t]
        out ^= s & comp[c]
    return out


# ---------------------------------------------------------------------------------------------------------
# 7. Emitted points, documented repairs, small_case_test, branch coverage, Yukon entrypoint
# ---------------------------------------------------------------------------------------------------------
# Documented padding repairs of the query circuit (proof.md section 4.5): each entry replaces rank-circuit
# gate `g` by the existing wire `w` (every consumer of g reads w instead), in the listed order; gates left
# without consumers are not built. Found and certified by an exact all-wire decision over every valid index.
REPAIRS = {SHAPES[0]: ((778, 707), (780, 779), (253, 252)), SHAPES[1]: ()}
# Board use of each native point: exponent -> ((shape index, conversion kind), ...).
GRID = {9: ((0, 'pad'), )}
# Small exhaustive query shapes and their repairs (same certification procedure, exhaustive).
SMALL_QUERY = (((5, 16, 2, 2), ()), ((6, 16, 2, 2), ((37, 15),)), ((5, 24, 2, 2), ()))
SMALL_SERVER = ((4, 3, 2), (5, 4, 2), (4, 12, 1), (5, 8, 2), (4, 3, 3))
SMALL_PROTOCOL = ((4, 3, 2), (4, 3, 3))


def point(index):
    shape = SHAPES[index]
    h, b, d, low_bits = shape
    side = server_closed_form(h, b, d)
    array_kind(h, b)
    Q = build_query(shape, REPAIRS[shape])
    net = Net()
    m = h * b
    A1 = [net.input(('a1', k)) for k in range(d * m)]
    A2 = [net.input(('a2', k)) for k in range(d * m)]
    E = [net.input(('e', t)) for t in range(m)]
    # Store physical positive wires at the client boundary. Component zero
    # is encoded by its complement. Net.gate compiles the sign into table 4.
    assert [c for c,w in enumerate(Q['comp']) if w < 0] == [0]
    assert all(w > 0 for w in Q['E'] + Q['q2'])
    state = [net.input(('physical_component', c)) for c in range(d)]
    comp = [~state[c] if w < 0 else state[c] for c,w in enumerate(Q['comp'])]
    out = build_reconstruction(net, h, b, d, A1, A2, E, comp)
    # Exactly one consumer per physical component wire and the intended truth table.
    masks = [(tt,b) for node in net.nodes[1:] if node[0] != 'in'
             for tt,a,b in (node,) if b in set(state)]
    assert masks == [(4 if c == 0 else 8, w) for c,w in enumerate(state)]
    GR = net.size([out])
    assert GR == recon_closed_form(h, b, d)
    assert Q['total'] == query_closed_form(shape, Q['rank_live'])
    return dict(id='p%d' % index, params=dict(groups=h, letters=b, components=d, low_bits=low_bits),
                n0=shape_numbers(shape)['n0'], servers=[side, dict(side)], GQ=Q['total'], GR=GR,
                kc='perfect', kp='perfect')


def native_points(k=None):
    ks = [k] if k is not None else sorted(GRID)
    seen, out = set(), []
    for kk in ks:
        for index, kind in GRID[kk]:
            if index not in seen:
                seen.add(index)
                out.append(point(index))
    return out


def field_tests():
    for q, poly in POLYNOMIALS.items():
        x, seen = 1, set()
        for _ in range(q - 1):
            seen.add(x)
            x = gf_mul(x, 2, q) if q > 2 else x
        assert q == 2 or len(seen) == q - 1, q          # 2 generates every nonzero element: a field
    for q in (3, 5, 13, 19):
        assert is_prime(q)
    return sorted(POLYNOMIALS)


def strength_two(h, b):
    tl = tiles(h, b)
    assert len(tl) == b * b
    for g1, g2 in combinations(range(h), 2):
        assert len({(t[g1], t[g2]) for t in tl}) == b * b
    return len(tl)


def bits_column(count, bit):
    """Integer whose bit k is bit `bit` of k, for k < count."""
    c, step = 0, 1 << bit
    block = ((1 << step) - 1) << step
    width = 2 * step
    while width < count:
        block |= block << width
        width *= 2
    return block & ((1 << count) - 1)


def eval_net(net, cols, mask, nodes=None):
    val = {}
    for u, nd in enumerate(net.nodes):
        if nd is None:
            continue
        if nd[0] == 'in':
            val[u] = cols.get(u, 0)
        else:
            t, a, b2 = nd
            x, y = val[a], val[b2]
            o = 0
            if t & 1: o |= ~x & ~y
            if t & 2: o |= ~x & y
            if t & 4: o |= x & ~y
            if t & 8: o |= x & y
            val[u] = o & mask
    return val


def rank_test():
    """The rank outputs on every valid high index (three reduced shapes)."""
    for groups, count, copies in ((6, 1, 3), (6, 3, 4), (7, 5, 2)):
        circuit, outputs, parts = rank_build(groups, count, copies)
        full = (1 << circuit.count) - 1
        values = [0] + [bits_column(circuit.count, pos) for pos in range(len(circuit.bits))]
        for table, first, second in circuit.nodes[len(values):]:
            value = 0
            for pos in range(4):
                if table >> pos & 1:
                    left = values[first] if pos & 2 else ~values[first]
                    right = values[second] if pos & 1 else ~values[second]
                    value |= left & right
            values.append(value & full)
        actual = [values[base(w)] ^ (full if w < 0 else 0) for w in outputs]
        triples = colex_triples(groups)
        ranks = product(range(copies), product(range(count), repeat=3), triples)
        for rank, (component, blocks, triple) in enumerate(ranks):
            expected = [pos == component for pos in range(copies)]
            expected += [pos == block for block in blocks for pos in range(count)]
            expected += [pos == group for start, group in reversed(list(enumerate(triple)))
                         for pos in range(start, start + groups - 2)]
            assert expected == [value >> rank & 1 for value in actual]
        assert rank + 1 == circuit.count
    return 3


def query_test(shape, repairs):
    """Whole query circuit on EVERY valid index: E and component flags equal the definition; the built count
    equals the closed form with I the live rank gates; the second query is E xor coins."""
    q = shape_numbers(shape)
    Q = build_query(shape, repairs)
    n0 = q['n0']
    mask = (1 << n0) - 1
    cols = {u: bits_column(n0, i) for i, u in enumerate(Q['index'])}
    val = eval_net(Q['net'], cols, mask)
    expE = [0] * q['m']
    expC = [0] * q['d']
    for x in range(n0):
        c, Es = target_E(shape, x)
        expC[c] |= 1 << x
        for t in Es:
            expE[t] |= 1 << x
    assert [val[e] for e in Q['E']] == expE
    assert [val[base(w)] ^ (mask if w < 0 else 0) for w in Q['comp']] == expC
    assert all(Q['net'].nodes[w] == (6, y, e) for w, y, e in zip(Q['q2'], Q['coins'], Q['E']))
    assert Q['total'] == query_closed_form(shape, Q['rank_live'])
    return dict(shape=shape, indices=n0, gates=Q['total'], rank_live=Q['rank_live'], repairs=len(repairs))


def server_test(h, b, d):
    """Built preprocessing equals the closed form; every stored row of every tile and key equals its definition
    for every basis database (bit-sliced over records); every pair of symbols lies in exactly one tile."""
    m = h * b
    net = Net()
    recs = records(h, b, d)
    db = {k: net.input(('x',) + k) for k in recs}
    rows = build_preprocess(net, h, b, d, db)
    built = sum(1 for nd in net.nodes if nd and nd[0] != 'in')
    cf = server_closed_form(h, b, d, block=1 << 20)
    assert built == cf['GP'], (built, cf['GP'])
    cols = {db[k]: 1 << i for k, i in recs.items()}
    val = eval_net(net, cols, (1 << len(recs)) - 1)
    for sym, table in rows:
        for key in range(1 << h):
            for c in range(d):
                for t in range(m):
                    w = table[key][c * m + t]
                    got = val[w] if w else 0
                    want = 0
                    for g1, g2 in combinations([g for g in range(h) if g != t // b and key >> g & 1], 2):
                        want |= 1 << recs[c, tuple(sorted((t, sym[g1], sym[g2])))]
                    assert got == want
    strength_two(h, b)
    return dict(shape=(h, b, d), GP=built, tiles=b * b, keys=1 << h, records=len(recs))


def protocol_test(h, b, d):
    """Every index x every mask x every basis database (linearity): built server tables, reads at the keys of
    both queries, built answer folds and the built reconstruction circuit return exactly the target record."""
    m = h * b
    net = Net()
    recs = records(h, b, d)
    R = len(recs)
    db = {k: net.input(('x',) + k) for k in recs}
    rows = build_preprocess(net, h, b, d, db)
    val = eval_net(net, {db[k]: 1 << i for k, i in recs.items()}, (1 << R) - 1)
    lit = lambda w: val[w] if w else 0
    # answers for every mask, computed by the built answer fold over the read rows
    fold = Net()
    reads = [[fold.input(('r', T, k)) for k in range(d * m)] for T in range(len(rows))]
    answer = build_answer(fold, rows, reads)
    assert sum(1 for nd in fold.nodes if nd and nd[0] != 'in') == (len(rows) - 1) * d * m
    masks = 1 << m
    RS = (R + 7) // 8 * 8                       # lane stride (bytes-aligned block of R records)
    lanes = masks * RS
    rcols = {}
    for T, (sym, table) in enumerate(rows):
        keyed = [table[keys_of(sym, [(M >> s) & 1 for s in range(m)])] for M in range(masks)]
        for k in range(d * m):
            rcols[reads[T][k]] = int.from_bytes(b''.join(lit(row[k]).to_bytes(RS // 8, 'little') for row in keyed),
                                                'little')
    aval = eval_net(fold, rcols, (1 << lanes) - 1)
    A = [aval[a] for a in answer]
    rec = Net()
    A1 = [rec.input(('a1', k)) for k in range(d * m)]
    A2 = [rec.input(('a2', k)) for k in range(d * m)]
    E = [rec.input(('e', t)) for t in range(m)]
    comp = [rec.input(('c', c)) for c in range(d)]
    out = build_reconstruction(rec, h, b, d, A1, A2, E, comp)
    assert rec.size([out]) == recon_closed_form(h, b, d)
    full = (1 << lanes) - 1
    q = shape_numbers((h, b, d, 0))
    ones = int.from_bytes(b''.join((1).to_bytes(RS // 8, 'little') for M in range(masks)), 'little')
    lowms = []
    for s in range(m):
        width = (1 << s) * RS
        unit = ((1 << width) - 1).to_bytes(width // 8, 'little') + bytes(width // 8)
        lowms.append(int.from_bytes(unit * (masks >> (s + 1)), 'little'))

    def xor_shift(col, e):
        """Lane block M -> block M xor e (answers at the second query)."""
        for s in range(m):
            if e >> s & 1:
                width = (1 << s) * RS
                col = ((col & lowms[s]) << width) | ((col >> width) & lowms[s])
        return col

    count = 0
    for x in range(q['n0']):
        c, Es = target_E((h, b, d, 0), x)
        e = sum(1 << t for t in Es)
        cols = {}
        for k in range(d * m):
            cols[A1[k]] = A[k]
            cols[A2[k]] = xor_shift(A[k], e)
        for t in range(m):
            cols[E[t]] = full if t in Es else 0
        for cc in range(d):
            cols[comp[cc]] = full if cc == c else 0
        v = eval_net(rec, cols, full)[out]
        comp_, tri = c, tuple(sorted(Es))
        assert v == ones << recs[comp_, tri], x
        count += masks * R
    return dict(shape=(h, b, d), indices=q['n0'], masks=masks, databases=R, executions=count)


def small_case_test():
    BRANCHES.clear()
    checked = dict(fields=field_tests(), rank=rank_test())
    checked['query'] = [query_test(s, r) for s, r in SMALL_QUERY]
    checked['server'] = [server_test(*s) for s in SMALL_SERVER]
    checked['protocol'] = [protocol_test(*s) for s in SMALL_PROTOCOL]
    checked['array_factors'] = [strength_two(h, f) for h, f in ((21, 32), (17, 128), (14, 32), (14, 13), (13, 64), (13, 19))]
    return checked


def branch_coverage_report(k=None, small=None):
    """Firings of every construction branch: in small_case_test (exhaustive) and in the emitted construction."""
    if small is None:
        small_case_test()
        small = dict(BRANCHES)
    BRANCHES.clear()
    for kk in ([k] if k is not None else sorted(GRID)):
        for index, kind in GRID[kk]:
            shape = SHAPES[index]
            h, b, d, low_bits = shape
            array_kind(h, b)
            build_query(shape, REPAIRS[shape])
            native_rank.cache_clear()
            build_query(shape, REPAIRS[shape])
            server_closed_form(h, b, d)
    params = dict(BRANCHES)
    names = sorted(set(small) | set(params))
    return [dict(branch=n, exhaustive_firings=small.get(n, 0), params_firings=params.get(n, 0)) for n in names]


# ---------------------------------------------------------------------------------------------------------
# 8. Certification of the emitted query circuit (mode "certify"; reads certificates/query-p<i>.txt)
# ---------------------------------------------------------------------------------------------------------
def certificate_coins(x, m):
    """Coins of the certificate execution with index x (any coins are valid executions)."""
    import random
    return random.Random(x * 2654435761 + 12345).getrandbits(m)


def _functions(net, index, count):
    """Decision-diagram function of every node over all index bits, inputs masked to [0, count)."""
    D = Diagram()
    bits = [D.node(pos, 0, -1) for pos in range(len(index))]
    valid = ~threshold(D, bits, count) if count < (1 << len(bits)) else -1
    pos = {u: i for i, u in enumerate(index)}
    f = {}
    for u, nd in enumerate(net.nodes):
        if nd is None:
            continue
        if nd[0] == 'in':
            f[u] = D.gate(8, bits[pos[u]], valid) if u in pos else None
        elif f[nd[1]] is not None and f[nd[2]] is not None:
            f[u] = D.gate(nd[0], f[nd[1]], f[nd[2]])
        else:
            f[u] = None
    return f


def repair_equivalence(index):
    """The repaired circuit computes exactly the native circuit's E bits and component flags on EVERY valid index
    (canonical decision diagrams over all index bits; shared diagram so equal functions have equal ids)."""
    shape = SHAPES[index]
    q = shape_numbers(shape)
    A = build_query(shape, ())
    B = build_query(shape, REPAIRS[shape])
    assert A['index'] == B['index']
    # both nets share the input numbering; evaluate them in one diagram
    D = Diagram()
    bits = [D.node(pos, 0, -1) for pos in range(len(A['index']))]
    valid = ~threshold(D, bits, q['n0'])
    out = []
    for Q in (A, B):
        pos = {u: i for i, u in enumerate(Q['index'])}
        f = {}
        for u in sorted(Q['net'].live(Q['E'] + [base(w) for w in Q['comp']])):
            nd = Q['net'].nodes[u]
            f[u] = D.gate(8, bits[pos[u]], valid) if nd[0] == 'in' else D.gate(nd[0], f[nd[1]], f[nd[2]])
        lit = lambda w: f[w] if w >= 0 else ~f[~w]
        out.append(([f[e] for e in Q['E']], [lit(w) for w in Q['comp']]))
    assert out[0] == out[1]
    return dict(native_gates=A['total'], repaired_gates=B['total'], outputs=len(out[0][0]) + len(out[0][1]))


def certificate_dir():
    from pathlib import Path
    mounted = Path('/snapshot/files')
    return (mounted if mounted.is_dir() else Path(__file__).resolve().parent) / 'certificates'


def full_refutation(index):
    """Every counted gate of the emitted query circuit, against 0, 1, either input, their negations and EVERY other
    existing non-descendant wire of the circuit and its negation (negations only where absorbable), is refuted by
    one of the certificate executions: the replacement changes an output (second query or component flag)."""
    shape = SHAPES[index]
    Q = build_query(shape, REPAIRS[shape])
    net, m = Q['net'], Q['numbers']['m']
    path = certificate_dir() / ('query-p%d.txt' % index)
    xs = [int(s) for s in path.read_text().split() if not s.startswith('#') and s.strip().isdigit()]
    n0 = Q['numbers']['n0']
    assert xs and all(0 <= x < n0 for x in xs)
    n = len(xs)
    mask = (1 << n) - 1
    cols = {}
    for i, u in enumerate(Q['index']):
        cols[u] = sum(((x >> i) & 1) << k for k, x in enumerate(xs))
    cy = [certificate_coins(x, m) for x in xs]
    for t, u in enumerate(Q['coins']):
        cols[u] = sum(((c >> t) & 1) << k for k, c in enumerate(cy))
    outputs = Q['q2'] + Q['comp']
    outset = set(base(o) for o in outputs)
    live = sorted(net.live(outputs))
    val = eval_net(net, cols, mask)
    cons = {}
    for u in live:
        nd = net.nodes[u]
        if nd[0] != 'in':
            cons.setdefault(nd[1], []).append(u)
            cons.setdefault(nd[2], []).append(u)
    valmap = {}
    for w in live:
        valmap.setdefault(val[w], []).append(w)
    gates = [u for u in live if net.nodes[u][0] != 'in']
    unrefuted = []
    for g in gates:
        # descendants (computed per gate)
        desc, stack = set(), list(cons.get(g, ()))
        while stack:
            u = stack.pop()
            if u not in desc:
                desc.add(u)
                stack.extend(cons.get(u, ()))
        changed = {g: val[g] ^ mask}
        obs = (val[g] ^ changed[g]) if g in outset else 0
        for u in sorted(desc):
            t, a, b2 = net.nodes[u]
            x, y = changed.get(a, val[a]), changed.get(b2, val[b2])
            o = 0
            if t & 1: o |= ~x & ~y
            if t & 2: o |= ~x & y
            if t & 4: o |= x & ~y
            if t & 8: o |= x & y
            o &= mask
            if o != val[u]:
                changed[u] = o
                if u in outset:
                    obs |= o ^ val[u]
        vg = val[g]
        assert obs, ('gate never observed', g)
        t, a, b2 = net.nodes[g]
        allow_neg = g not in outset
        cands = [0, mask]
        if obs == mask:
            cands += [val[w] for w in valmap.get(vg, ()) if w != g and w not in desc]
            if allow_neg:
                cands += [val[w] ^ mask for w in valmap.get(vg ^ mask, ()) if w != g and w not in desc]
            if any((vg ^ c) & obs == 0 for c in cands):
                unrefuted.append(g)
            continue
        for w in live:
            if w == g or w in desc:
                continue
            if (vg ^ val[w]) & obs == 0 or ((allow_neg or w in (a, b2)) and allow_neg and (vg ^ val[w] ^ mask) & obs == 0):
                unrefuted.append(g)
                break
        else:
            if any((vg ^ c) & obs == 0 for c in cands):
                unrefuted.append(g)
    assert not unrefuted, unrefuted[:20]
    return dict(point='p%d' % index, gates=len(gates), wires=len(live), executions=n)


def certify(k):
    out = []
    for index, kind in GRID[k]:
        r = repair_equivalence(index)
        r.update(full_refutation(index))
        out.append(r)
    return out


def converted_scores(k):
    """W, S, C, L, P of every conversion used at n = 10^k, computed from the emitted costs (rules section 5)."""
    out = []
    for index, kind in GRID[k]:
        p = point(index)
        if kind != 'pad':
            raise ValueError('conversion %r is not emitted by this package' % kind)
        assert p['n0'] >= 10 ** k
        s = p['servers']
        out.append(dict(conversion=kind, x=p['id'], W=str(max(BLOCK * x['R'] + x['GA'] for x in s)),
                        S=str(max(x['S'] for x in s)), C=str(max(x['Cq'] + x['Ca'] for x in s)),
                        L=str(p['GQ'] + p['GR']), P=str(max(x['S'] + x['GP'] for x in s))))
    return out


def _entrypoint():
    import json, sys
    raw = sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p['servers'][0]
            print(p['id'], p['params'], 'n0=%d' % p['n0'], 'W=%d' % (BLOCK * s['R'] + s['GA']), 'S=%d' % s['S'],
                  'C=%d' % (s['Cq'] + s['Ca']), 'L=%d' % (p['GQ'] + p['GR']), 'P=%d' % (s['S'] + s['GP']))
        return
    req = json.loads(raw)
    mode = req.get('mode')
    if mode == 'small_case_test':
        checked = small_case_test()
        rows = branch_coverage_report(int(req['k']), dict(BRANCHES))
        import resource
        checked['peak_rss_mb'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
        print(json.dumps(dict(mode='small_case_test', passed=True, checked=checked,
                              branches_covered=all(r['exhaustive_firings'] > 0 for r in rows if r['params_firings'] > 0),
                              branch_coverage=rows)))
    elif mode == 'size':
        k = int(req['k'])
        out = []
        for p in native_points(k):
            s1, s2 = p['servers']
            out.append(dict(id=p['id'], n0=str(p['n0']),
                            s1=[str(s1[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
                            s2=[str(s2[f]) for f in ('S', 'R', 'B', 'U', 'GA', 'GP', 'Cq', 'Ca')],
                            gq=str(p['GQ']), gr=str(p['GR']), kc='p', kp='p'))
        print(json.dumps(dict(mode='size', k=k, count=len(out), pts=out, scores=converted_scores(k))))
    elif mode == 'certify':
        import resource, time
        t0 = time.time()
        res = certify(int(req['k']))
        print(json.dumps(dict(mode='certify', k=int(req['k']), passed=True, points=res, seconds=round(time.time() - t0, 1),
                              peak_rss_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)))
    else:
        raise ValueError('unknown mode: %r' % (mode,))


if __name__ == '__main__':
    _entrypoint()
