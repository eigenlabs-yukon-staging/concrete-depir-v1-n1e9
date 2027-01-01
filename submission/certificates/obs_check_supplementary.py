#!/usr/bin/env python3
"""SUPPLEMENTARY (not a premise of the proof). Real-size witness check for the matrix points' index-digit circuit against the decoder's index-0 nodes.

Usage (from submission/certificates/):  python3 -I -B obs_check_supplementary.py ../costs.py            (every matrix point listed in that costs.py)

What it checks (proof.md, Lemma 4.1 part E5, the divider-wire case; other-wire replacements, supplementary). For a matrix point the client splits the index
x into (lane, d) with the package's own digit builder `cdg_digits` (lane field first, matrix field K last, the matrix
field flagged as decoded). The reduced one-hot decoder of d contains, for t = 1 .. nb-2 (nb = width(K)), the
index-0 node N(0,t) = [the low t+1 bits of d are all 0], which is observable exactly on the executions with
d >= 2^(t+1). For every gate wire u of the digit circuit and every index wire u, and for u and NOT u, the script
looks for a sampled valid execution with d >= 2^(t+1) on which u differs from N(0,t). Finding one refutes the
replacement of N(0,t) by u (or NOT u) on an execution where N(0,t) is observable. The report lists every pair that is
NOT refuted (expected: none).

Samples: 16,384 valid indices per point (the 2,048 smallest and 2,048 largest indices below n0, and 12,288 from a
fixed linear congruential sequence over [0, n0)), plus targeted indices: for every t, the digits j*2^(t+1) - 1,
j*2^(t+1), j*2^(t+1) + 1 (j = 1..64) in the first, last and middle lane. All deterministic. Evaluation is exact and bit-sliced
on Python integers. Standard library only.
"""
import importlib.util
import json
import sys


def load(path):
    import os
    path = os.path.abspath(path)
    sys.path.insert(0, os.path.dirname(path))
    spec = importlib.util.spec_from_file_location('pkg_costs', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def samples(n0, count=16384):
    edge = min(2048, n0 // 4)
    out = list(range(edge)) + list(range(max(edge, n0 - edge), n0))
    x = 0x9E3779B97F4A7C15 % n0
    seen = set(out)
    while len(out) < count and len(seen) < n0:
        x = (6364136223846793005 * x + 1442695040888963407) % (1 << 64)
        v = x % n0
        if v not in seen:
            seen.add(v)
            out.append(v)
    return out


def evaluate(m, circuit, inputs, values):
    """Bit-sliced values of every node: values[k] gives the k-th sample's index."""
    count = len(values)
    full = (1 << count) - 1
    val = {m.rc.ZERO: 0, m.rc.ONE: full}
    for pos, wire in enumerate(inputs):
        word = 0
        for k, v in enumerate(values):
            if (v >> pos) & 1:
                word |= 1 << k
        val[wire] = word
    for node, nd in enumerate(circuit.nodes):
        if node in val:
            continue
        if nd[0] == 'not':
            val[node] = full & ~val[nd[1]]
        elif nd[0] == 'g':
            a, b, table = val[nd[2]], val[nd[3]], nd[1]
            word = 0
            if table & 1:
                word |= ~a & ~b
            if table & 2:
                word |= ~a & b
            if table & 4:
                word |= a & ~b
            if table & 8:
                word |= a & b
            val[node] = word & full
    return val, full


def check_point(m, pid, args, kwargs):
    sizes, lanes = list(args[0]), args[3]
    assert len(sizes) == 1, 'matrix points only'
    K = sizes[0]
    n0 = lanes * K
    circuit = m.rc.Circuit()
    index = [circuit.input() for _ in range(m.width(n0))]
    start = len(circuit.nodes)
    fields = m.cdg_digits(m.rc, circuit, index, (lanes, K), None, [False, True])
    core = [u for u in range(start, len(circuit.nodes)) if circuit.nodes[u][0] == 'g']
    xs = samples(n0)
    # targeted samples: for every t, digits that are multiples of 2^(t+1) (where N(0,t) = 1) and their neighbours,
    # each in the first, last and a middle lane
    extra = set()
    width_k = m.width(K)
    for t in range(1, width_k - 1):
        step = 1 << (t + 1)
        for j in range(1, min(64, (K - 1) // step) + 1):
            for d in (j * step - 1, j * step, j * step + 1):
                if 0 <= d < K:
                    for lane in (0, lanes - 1, lanes // 2):
                        extra.add(lane + lanes * d)
    have = set(xs)
    xs += sorted(extra - have)
    val, full = evaluate(m, circuit, index, xs)
    dbits = list(fields[1])
    nb = len(dbits)
    # digit value per sample, from the circuit's own field wires (exact on the low bits used below)
    dvals = [0] * len(xs)
    for j, w in enumerate(dbits):
        word = val[w]
        for k in range(len(xs)):
            if (word >> k) & 1:
                dvals[k] |= 1 << j
    wires = core + list(index)
    pairs, unrefuted, min_obs = 0, [], None
    for t in range(1, nb - 1):
        g = obs = 0
        for k, d in enumerate(dvals):
            if d % (1 << (t + 1)) == 0:
                g |= 1 << k
            if d >= (1 << (t + 1)):
                obs |= 1 << k
        nobs = bin(obs).count('1')
        min_obs = nobs if min_obs is None else min(min_obs, nobs)
        for u in wires:
            for neg in (0, 1):
                v = (full & ~val[u]) if neg else val[u]
                pairs += 1
                if ((v ^ g) & obs) == 0:
                    unrefuted.append((u, neg, t))
    return dict(id=pid, K=K, lanes=lanes, n0=n0, samples=len(xs), digit_gates=len(core), field_bits=nb,
                pairs_checked=pairs, min_observable_samples=min_obs, unrefuted=unrefuted[:20],
                n_unrefuted=len(unrefuted))


def main():
    m = load(sys.argv[1])
    for pid, name, args, kwargs in m.POINTS:
        if name != 'rect_point' or len(args[0]) != 1:
            continue
        print(json.dumps(check_point(m, pid, args, kwargs)), flush=True)


if __name__ == '__main__':
    main()
