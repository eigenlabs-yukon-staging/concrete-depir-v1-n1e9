# Cube and matrix two-server PIR at n = 10^9

This submission declares 5 native points for the Concrete DEPIR track at database size n = 10^9 bits (rules.md revision 6.4). Each point is a perfectly correct, perfectly private two-server scheme in the Boolean circuit model: correctness error 0 and privacy error 0 (each server's view is independent of the index). All costs are exact integers computed by `costs.py` and proved in `proof.md`. The board applies padding (n0 >= n) or copies (n0 < n) to each native point; the conversion used for each point is listed below.

## Credit

> Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra, Claude Opus 5.5 and Gemini 4 Neon); builds on Chor, Goldreich, Kushilevitz and Sudan, Private Information Retrieval (FOCS 1995; J. ACM 45(6), 1998) and Beimel, Ishai and Malkin, Reducing the Servers' Computation in Private Information Retrieval: PIR with Preprocessing (CRYPTO 2000; J. Cryptology 17(2), 2004). Submitted on the harness's behalf.

## The construction in brief

The client splits the index i into a lane number and d coordinates (c_0, ..., c_{d-1}) with a mixed-radix digit circuit built from exact divisions by constants, turns each coordinate into a one-hot vector with a NOT-free decoder, and sends one server a uniform mask per axis and the other server the mask XOR the one-hot vector (in the short coding one mask bit per axis is omitted and restored by the servers from a parity rule). Each server answers with parities of database cells selected by its masks, read from tables of partial sums precomputed over chunks of each axis and laid out in w = 32768-bit blocks. Over GF(2), the two answers differ exactly in the terms that involve the target cell, so XORing matching parts of the two answers leaves the target bit of every lane, and a final selection picks the lane of the index.

Gate counts follow rules.md section 3: every gate of at most two inputs costs 1, wires, fan-out and constants are free. The index-digit circuit is built by `costs.py` and its live gates counted (procedure-defined); when the lane count is a power of two it is pure wiring with no gates, so the whole query count is closed form. The one-hot decoder, the flips, and the answer, preprocessing and reconstruction counts are exact closed forms proved in `proof.md`, and `small_case_test` builds every one of these circuits at small parameters with the same code and checks the count and the function on every valid input.

## The points at this size

| id | variant | conversion | n0 | W | S | C | L | P |
|---|---|---|---:|---:|---:|---:|---:|---:|
| p01 | mat-tab-stripes-short | pad | 1,000,013,824 | 95,287,092 | 99,368,363,360,256 | 63,285 | 222,617 | 198,735,679,062,016 |
| p02 | mat-tab-stripes-short | pad | 1,000,013,824 | 175,044,404 | 255,550,554,112 | 63,285 | 222,617 | 510,013,571,072 |
| p03 | mat-tab-stripes-short | pad | 1,000,013,824 | 218,756,916 | 63,988,301,824 | 63,285 | 222,617 | 126,867,210,240 |
| p04 | mat-tab-stripes-short | pad | 1,000,013,824 | 300,021,556 | 15,997,075,456 | 63,285 | 222,617 | 30,844,125,184 |
| p05 | mat-tab-stripes-short | pad | 1,000,013,824 | 500,037,428 | 3,999,793,152 | 63,285 | 222,617 | 6,749,552,640 |

Exact parameters of each point (the arguments of the constructor in `costs.py`):

- `p01`: `rect_point([30518], "tab", [1454], 32768, "stripes", true, 32768)`, n0 = 1,000,013,824, client query gates G_Q = 91,548, reconstruction gates G_R = 131,069; one-dimensional matrix scheme over many parallel lanes with precomputed tables, striped layout, short coding.
- `p02`: `rect_point([30518], "tab", [2671], 32768, "stripes", true, 32768)`, n0 = 1,000,013,824, client query gates G_Q = 91,548, reconstruction gates G_R = 131,069; one-dimensional matrix scheme over many parallel lanes with precomputed tables, striped layout, short coding.
- `p03`: `rect_point([30518], "tab", [3338], 32768, "stripes", true, 32768)`, n0 = 1,000,013,824, client query gates G_Q = 91,548, reconstruction gates G_R = 131,069; one-dimensional matrix scheme over many parallel lanes with precomputed tables, striped layout, short coding.
- `p04`: `rect_point([30518], "tab", [4578], 32768, "stripes", true, 32768)`, n0 = 1,000,013,824, client query gates G_Q = 91,548, reconstruction gates G_R = 131,069; one-dimensional matrix scheme over many parallel lanes with precomputed tables, striped layout, short coding.
- `p05`: `rect_point([30518], "tab", [7630], 32768, "stripes", true, 32768)`, n0 = 1,000,013,824, client query gates G_Q = 91,548, reconstruction gates G_R = 131,069; one-dimensional matrix scheme over many parallel lanes with precomputed tables, striped layout, short coding.

## Records held

None. On the harness's reference board for n = 10^9 these points are admitted interior frontier points without a record cell. The headline point of submission.json (`p01`) is the point with the smallest W*C.

## Further points of these schemes at this size

The reference board lists 19 further points of these scheme families at this size. They are not part of this submission; they will be submitted separately once their circuits have passed the same padding checks.

## Repairs relative to the earlier version

Earlier versions of some of these circuits contained gates that the padding rule of rules.md section 5 (kind 3) forbids; they were removed or rebuilt (proof.md, repairs section), which only lowers costs. Values that changed relative to the earlier version:

- `p01`: L 222,618 -> 222,617.
- `p02`: L 222,618 -> 222,617.
- `p03`: L 222,618 -> 222,617.
- `p04`: L 222,618 -> 222,617.
- `p05`: L 222,618 -> 222,617.

## Padding evidence

What is certified at all 5 listed points (proof.md section 4 states the exact scope): no gate of any circuit in any stage (query, preprocessing, server answer, or reconstruction) can be replaced by 0, 1, either of its own inputs, or **any non-descendant existing wire or its negation** on every valid execution (rules.md section 5, kind 3, full arbitrary-wire standard; zero standalone NOT gates). Because every declared point at $n = 10^9$ has power-of-two strand count $k = w = 32768$, the digit circuit has 0 gates and every stripe is full (zero layout selection gates, chunk decoders, or flags). The full arbitrary-wire proof across all four stages is given in `proof.md` section 4, and the real-size verification (0 digit gates, full-stripe layout, and an exhaustive 30,518-digit all-wire ODC check on the 61,031-gate reduced decoder) executes automatically inside `small_case_test` (`part: certify`) as a Python-version-stable initial run (no `sys.settrace` dependency). Additional standalone checkers remain in `certificates/`:

```
cd certificates
python3 -I -B digits_restricted.py ../costs.py          # digit circuit check (0 gates at n = 10^9)
python3 -I -B layout_check.py ../costs.py              # full-stripe tables, single root
python3 -I -B obs_check_supplementary.py ../costs.py    # supplementary witness check
```
Each prints one JSON line per point; the expected outputs are the `.log` files beside them.

## How to run the tests

```
echo '{"mode": "small_case_test", "k": 9, "part": "all"}' | python3 -I -B costs.py       # exhaustive small cases
echo '{"mode": "small_case_test", "k": 9, "part": "certify"}' | python3 -I -B costs.py   # real-size all-wire ODC certification
echo '{"mode": "size", "k": 9}' | python3 -I -B costs.py                                  # the declared native points
```

`small_case_test` builds, at small parameters, the query, both servers' answer circuits, the preprocessing and the reconstruction at gate level with the same code that defines the counted circuits; it runs the whole protocol on every index and every mask value against several databases (unit databases included, so by linearity every database), checks each gate count against the closed form or built count used at the listed points, and checks that each server's view has the same distribution for every index. The coverage run traces the same tests and fails unless every branch taken while building the listed points is also taken by the tests. The size run prints the declared native points; the `depir_point` check in submission.json recomputes W, S, C, L and P of the headline point from its native point and conversion. Python standard library only; all integers exact.


## Independent count at the five claimed tuples

Here k equals one block exactly. The only varying parameter is M, the number of chunks. Divide 30,518 by M with quotient d and remainder r. Each short chunk stores one block per subset. Each of the r longer chunks doubles that block count. Hence S = (M+r) 2^d w. The empty subset and the singletons require no parity gates, so GP = S − (M+30,518)w. One whole block is read for each chunk. Answering takes 30,516 gates to complete the query and (M−1)w XORs to combine the M words. Thus W = Mw + GA. This specializes the proof to the five native layouts, without changing any circuit.

| M | d | r | S | GP | GA | W |
|---|---|---|---|---|---|---|
| 1454 | 20 | 1438 | 99368363360256 | 99367315701760 | 47642420 | 95287092 |
| 2671 | 11 | 1137 | 255550554112 | 254463016960 | 87521076 | 175044404 |
| 3338 | 9 | 476 | 63988301824 | 62878908416 | 109377332 | 218756916 |
| 4578 | 6 | 3050 | 15997075456 | 14847049728 | 150009652 | 300021556 |
| 7630 | 3 | 7628 | 3999793152 | 2749759488 | 250017588 | 500037428 |
