#!/usr/bin/env python3
"""Certificate: the index-digit circuit of every matrix point has no gate replaceable by {0, 1, a, NOT a, b, NOT b}.

Usage (from submission/certificates/):  python3 -I -B digits_restricted.py ../costs.py > digits_restricted.log

For every matrix point listed in ../costs.py (POINTS), with strand count k and matrix size K:
  * k a power of two: the digit circuit is pure wiring; the script asserts that cdg.digits_size((k, K), ...) == 0.
  * otherwise: it runs the shared module's exact step-state enumeration cdg.certify_steps((k, K), None,
    [None, 'reduced'], other_wire=False) (clean_digits.py, shipped beside costs.py). That procedure rebuilds the
    divider's step templates, enumerates every reachable step state exactly (proof.md, Lemma D1), checks that every
    step is exact on its states (D2), and for every (gate, replacement in {0, 1, a, NOT a, b, NOT b}) pair that
    changes the gate on some reachable state returns a witness of one of the kinds of Lemma D3. The script asserts:
    no unwitnessed pair, no inexact state, no ambiguous encoding, union_exact (the built digit circuit is exactly the
    disjoint union of the step templates), and that the number of template gates equals the built digit-gate count
    cdg.digits_size(...) used by digit_query_gates.
Standard library only; deterministic; a few seconds per package.
"""
import importlib.util
import json
import os
import sys


def load(path):
    path = os.path.abspath(path)
    sys.path.insert(0, os.path.dirname(path))
    spec = importlib.util.spec_from_file_location('pkg_costs', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    m = load(sys.argv[1] if len(sys.argv) > 1 else '../costs.py')
    cdg = m.cdg
    ok = True
    for pid, name, args, kwargs in m.POINTS:
        if name != 'rect_point' or len(args[0]) != 1:
            continue
        K, lanes = args[0][0], args[3]
        built = cdg.digits_size(m.rc, (lanes, K), None, [False, True])
        row = dict(id=pid, K=K, lanes=lanes, digit_gates_built=built)
        if lanes & (lanes - 1) == 0:
            row['kind'] = 'pure wiring'
            row['pass'] = built == 0
        else:
            rep = cdg.certify_steps((lanes, K), None, [None, 'reduced'], other_wire=False)
            row.update(kind='certify_steps', pairs=rep['pairs'], witness_kinds=rep['kinds'],
                       template_gates=rep['template_gates'], unwitnessed=len(rep['unwitnessed']),
                       inexact=len(rep['inexact']), ambiguous=len(rep['ambiguous']), union_exact=rep['union_exact'],
                       skipped_large=len(rep['skipped_large']))
            row['pass'] = (not rep['unwitnessed'] and not rep['inexact'] and not rep['ambiguous']
                           and rep['union_exact'] and not rep['skipped_large']
                           and rep['template_gates'] == built and rep['pairs'] == 6 * built)
        ok = ok and row['pass']
        print(json.dumps(row), flush=True)
    print(json.dumps(dict(all_pass=ok)))
    assert ok


if __name__ == '__main__':
    main()
