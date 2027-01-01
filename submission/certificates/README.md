# certificates/

Plain-text certificates for proof.md. None of them is an initial run; run them by hand from this folder with the
package's own `../costs.py` (which loads `../clean_digits.py`). Standard library only, deterministic.

| file | role | what it checks |
|---|---|---|
| `digits_restricted.py` | **premise** of proof.md §4, Lemma D4 | for every matrix point in `../costs.py`: the index-digit circuit has no gate replaceable by 0, 1, an own input or its negation. Non-power-of-two strand count: runs `cdg.certify_steps((k, K), None, [None, 'reduced'], other_wire=False)` and asserts every (gate, replacement) pair is examined (6 per gate) and witnessed (kinds a-g of Lemma D3), no inexact state, no ambiguous encoding, `union_exact`, template gates == `cdg.digits_size`. Power-of-two strand count: asserts the digit circuit has no gate. |
| `digits_restricted.log` | expected output | one JSON line per point, then `{"all_pass": true}` |
| `layout_check.py` | **premise** of proof.md §4, Lemma 4.4 | for every matrix point in `../costs.py`: k is a multiple of w, every table tile is full stripes (length a multiple of w), and the tensor plan has one root |
| `layout_check.log` | expected output | one JSON line per point, then `{"all_pass": true}` |
| `obs_check_supplementary.py` | **supplementary** (proof.md §4, Supplementary, decoder other-wire case) | for the decoder's index-0 nodes N(0,t), every digit-circuit and index wire (and its negation) differs from N(0,t) on a deterministic sampled valid execution with digit >= 2^(t+1) (where N(0,t) is observable) |
| `obs_check_supplementary.log` | expected output | one JSON line per point, `n_unrefuted: 0` |

Commands:

    python3 -I -B digits_restricted.py ../costs.py > digits_restricted.log
    python3 -I -B layout_check.py ../costs.py > layout_check.log
    python3 -I -B obs_check_supplementary.py ../costs.py > obs_check_supplementary.log

Runtime: seconds per package.
