# Split full download: each server stores one half of the database

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described (no upper bounds are used). `costs.py` evaluates the cost theorem (§5) and lists the one native point
> (§6). No prior results are cited.

Notation. `w = 32768`. For a database `x ∈ {0,1}^{n0}`, bit positions are `0, …, n0 − 1`. `⌈·⌉`, `⌊·⌋` are
ceiling and floor. `ℓ = max(1, ⌈log₂ n0⌉)` is the number of index wires (rules §3). A "literal" is a wire or its
negation. All gates are two-input Boolean functions (cost 1); wires, fan-out and constants are free (rules §3).

## 0. The theorem

**Parameters and range.** Integers `n0` and `λ` with

    λ ≥ 2,    n0 > 2^λ,    ρ ≥ 2,

where `R = ⌈n0 / 2^λ⌉` (so `R ≥ 2`) and `ρ = n0 − (R − 1)·2^λ ∈ [1, 2^λ]` (the number of database bits in the last
"row" of the client's selector; the condition `ρ ≥ 2` excludes exactly the `n0 ≡ 1 (mod 2^λ)` cases). Put
`h1 = ⌈n0/2⌉` and `h2 = ⌊n0/2⌋` (so `h1 ≥ h2 ≥ 3`).

**Theorem.** For every `(n0, λ)` in this range there is a two-server PIR scheme for `n0`-bit databases with
**perfect correctness** (`ε_c = 0`) and **perfect privacy** (`ε_p = 0`), whose circuits have exactly:

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` (bits stored) | `h1` | `h2` |
| `R_j` (read nodes) | `⌈h1/w⌉` | `⌈h2/w⌉` |
| `B_j` (distinct blocks read) | `⌈h1/w⌉` | `⌈h2/w⌉` |
| `U_j` (distinct stored bits used) | `h1` | `h2` |
| `G_A,j` (answer gates) | `0` | `0` |
| `G_P,j` (preprocessing gates) | `0` | `0` |
| `C_q,j` (query bits) | `0` | `0` |
| `C_a,j` (answer bits) | `h1` | `h2` |

and, for the client,

    G_Q = 0,
    G_R = Dec(λ) + (R − 1)·(2^{λ+1} − 1) + (2ρ − 1) + 3·(R − 1),

where `Dec(1) = 0` and `Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)` for `k ≥ 2` (the gate count of the decoder of
§4.3; e.g. `Dec(2) = 4`, `Dec(3) = 12`, `Dec(4) = 24`, `Dec(7) = 164`, `Dec(8) = 304`, `Dec(15) = 33,236`).
Server 1 is the larger server in every maximum, so the scored costs are

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1.

## 1. The scheme

**Preprocessing (layout).** Server 1 stores `DS_1 = (x_0, …, x_{h1−1})`: stored bit position `p` holds `x_p`.
Server 2 stores `DS_2 = (x_{h1}, …, x_{n0−1})`: stored bit position `p` holds `x_{h1+p}`. Hence `S_1 = h1`,
`S_2 = h2`. Block `t` of `DS_j` is positions `[t·w, (t+1)·w)`; the last block `⌈h_j/w⌉ − 1` holds
`h_j − w·(⌈h_j/w⌉ − 1) ∈ [1, w]` stored bits, and positions at or beyond `S_j` read as constant zeros (rules §3).
Preprocessing is pure wiring: `G_P,j = 0`.

**Query.** The client uses no coins and computes nothing: both queries are the empty string (`C_q,j = 0`). Its
state is the index `i` (`ℓ` wires).

**Answer.** Server `j` has `⌈h_j/w⌉` read nodes, read node `t` at the constant address `t` (empty computed offset,
constant base `t ∈ [0, ⌈S_j/w⌉)`). Its answer `a_j` is the first `h_j` output wires of the concatenation of the read
outputs in order of `t`, i.e. `a_j = DS_j` bit for bit. This is wiring: `G_A,j = 0`, `C_a,j = h_j`. The zero
positions beyond `S_j` in the last block are not part of the answer.

**Reconstruction.** The client forms `y = a_1 ‖ a_2`, so `y_u = x_u` for all `u < n0`, and outputs `y_i` with the
selector circuit of §4.3.

## 2. Correctness

For every database `x` and every index `i < n0`, `a_1 ‖ a_2 = x` (by the layout), and the selector outputs
`y_i` on every valid index (Lemma 3 in §4.3). The scheme uses no coins, so the output is `x_i` with probability 1:
`ε_c = 0`, declared `kc = "perfect"`.

## 3. Privacy

Server `j`'s view is `DS_j`, its (empty) coins, the query, the blocks read and the answer. The query is the empty
string for every index, and the blocks read and the answer are fixed functions of `DS_j` (constant addresses).
So for every database and every two indices `i, i'`, the view has exactly the same distribution (it is a fixed
value): statistical distance 0, `ε_p = 0`, declared `kp = "perfect"`.

## 4. Circuits and exact counts

### 4.1 Preprocessing and storage

`DS_j` is a copy of `h_j` database bits (wiring). `S_j = h_j`, `G_P,j = 0`. Every stored bit is forwarded to the
answer (an output) on every execution, so `U_j = S_j` and no stored bit is padding (kind 1).

### 4.2 Answer

`R_j = ⌈h_j/w⌉` read nodes at the distinct constant addresses `0, …, ⌈h_j/w⌉ − 1`, so `B_j = R_j` on every
execution. Every address is in `[0, ⌈S_j/w⌉)`. No gates: `G_A,j = 0`. Every read node has at least one output wire
below `S_j` (block `t` contains position `t·w < h_j`), and every such wire is an answer output, so no read can be
removed (removing one would replace answer bits that vary with the database by constants or other wires).
`W_j = w·R_j`.

### 4.3 Reconstruction: `G_R`

Write the index as `i = H·2^λ + l` with `l = i mod 2^λ` (the low `λ` index wires) and `H = ⌊i/2^λ⌋` (the high
`ℓ − λ` wires). Both are wiring. Since `2^λ < n0 ≤ 2^ℓ`, `ℓ ≥ λ + 1`, and `R = ⌈n0/2^λ⌉` satisfies
`2^{ℓ−λ−1} < R ≤ 2^{ℓ−λ}`, so `⌈log₂ R⌉ = ℓ − λ`. Row `a ∈ [0, R)` consists of the positions `u = a·2^λ + b` with
`b ∈ [0, 2^λ)` and `u < n0`: rows `0, …, R − 2` are full (`2^λ` positions) and row `R − 1` has `ρ` positions.

The circuit has three parts.

**(a) Decoder, `Dec(λ)` gates.** It outputs the `2^λ` minterms `L_b = [l = b]`, `b ∈ [0, 2^λ)`. Recursively, a
decoder on `k` bits returns, for each value `b < 2^k`, a literal equal to `[bits = b]`:

- `k = 1`: the two literals `¬l_0` (value 0) and `l_0` (value 1); no gate.
- `k ≥ 2`: split the bits into the low `k1 = ⌈k/2⌉` and the high `k − k1 = ⌊k/2⌋` bits, build both sub-decoders,
  and for every `b < 2^k` emit one gate `[lo-literal(b mod 2^{k1}) = 1] ∧ [hi-literal(⌊b/2^{k1}⌋) = 1]`; the
  polarities of the two literals are absorbed into the gate's truth table (`table = 2^{2·pu + pv}` in
  `costs.build_decoder`), so no NOT gate is ever built.

For `k ≥ 2` the `2^k` emitted gates compute `2^k` distinct functions; their inputs are non-constant and never two
copies of one wire or a wire and its negation, and no two have the same `(table, inputs)` key (gates sharing an
input pair, e.g. all four gates when `k = 2`, differ in their truth table), so none folds or merges, and every sub-decoder output is used by some emitted gate. Hence
`Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)` and `Dec(1) = 0`. (Since `λ ≥ 2`, all `L_b` are gate outputs.)

**(b) Rows, `(R − 1)(2^{λ+1} − 1) + (2ρ − 1)` gates.** For each row `a` and each position `u = a·2^λ + b` in it, one
AND gate `T_{a,b} = L_b ∧ y_u`; then `z_a = T_{a,0} ∨ T_{a,1} ∨ … ∨ T_{a,last}` as a left-to-right chain of OR gates.
A full row costs `2^λ` ANDs and `2^λ − 1` ORs, the last row `ρ` ANDs and `ρ − 1` ORs. All gate inputs are distinct
non-constant wires (each `y_u` is used once), so nothing folds or merges.

**(c) Row multiplexer, `3(R − 1)` gates.** `out = ` the reference mux tree (`reference_circuits.build_mux_tree`,
the construction charged as `M(R, 1)` in rules §5) over the `R` one-bit strings `z_0, …, z_{R−1}`, indexed by the
`ℓ − λ = ⌈log₂ R⌉` wires of `H`: at level `k = 0, 1, …` consecutive items are paired by
`MUX(H_k, u, v) = u ⊕ (H_k ∧ (u ⊕ v))` (3 gates) and an unpaired last item is carried up. It has `R − 1` MUXes;
all their inputs are distinct non-constant wires, so it has exactly `3(R − 1)` gates. At level `k` every item is
the selection among a group of `2^k` consecutive rows, except possibly the last item; in particular the left input
`u` of every MUX is a complete group of `2^k` rows.

Summing (a)–(c) gives `G_R` of §0. The circuit contains no NOT gate and every gate feeds the output.

**Lemma 3 (function).** For every valid index `i = H·2^λ + l < n0` and every `y`, `out = y_i`.

*Proof.* Exactly one `L_b` is 1, namely `b = l`. Row `H` contains position `i` (since `i < n0`), so
`z_H = L_l ∧ y_i = y_i` (all other terms of row `H` are 0). The mux tree on a valid index `H < R` outputs `z_H`:
at each level the MUX on the path to the group containing `H` selects, by bit `H_k`, the child group containing `H`
(the reference mux-tree property). ∎

**No removable gate (rules §5 kind 3).** We show that for every gate `g` and every replacement of `g` by
`0`, `1`, an input wire `a`, `¬a`, the other input `b` or `¬b`, some valid execution (database `x`, index
`i < n0`) changes the output. Below, "the output is `z_H`" and "the output is the MUX output" use Lemma 3's path
argument: if `H` lies in the group of a MUX, every MUX above it routes that MUX's output to `out`.

- *Row AND `T = T_{a,b} = L_b ∧ y_u`* (`u = a·2^λ + b`). Take `i = u` (valid). With `x = e_u` (only `x_u = 1`) the
  output is `T = 1`: replacing by `0` or by `¬L_b` (= 0) or by `¬y_u` (= 0) gives 0. With `x = 0` the output is
  `T = 0`: replacing by `1`, or by `L_b` (= 1), gives 1. For the replacement by `y_u`: row `a` has at least two
  positions (full rows have `2^λ ≥ 4`; the last has `ρ ≥ 2`), so take `i = a·2^λ + b'` with `b' ≠ b` in row `a`
  and `x = e_u`: the true output is `x_i = 0`, but with `T` replaced by `y_u = 1`, `z_a = 1` and the output is 1.
- *Row OR `A_k = A_{k−1} ∨ T_{a,k}`* (in row `a`, `k ≥ 1`). Take `i = a·2^λ + l` with `l ≤ k` in row `a` and
  `x ∈ {0, e_i}`. All other terms of row `a` are 0, so `A_k = x_i` and the output is `A_k`. Replacement by `0`:
  `x = e_i`. By `1`: `x = 0`. By `A_{k−1}`: `l = k`, `x = e_i` (`A_{k−1} = 0 ≠ 1`). By `¬A_{k−1}`: `l = k`,
  `x = 0` (`¬A_{k−1} = 1 ≠ 0`). By `T_{a,k}`: `l = k − 1`, `x = e_i` (`T_{a,k} = 0 ≠ 1`). By `¬T_{a,k}`: `l = k`,
  `x = e_i` (`¬T_{a,k} = 0 ≠ 1`).
- *MUX gates* `d = u ⊕ v`, `e = H_k ∧ d`, `o = u ⊕ e` of a MUX at level `k` whose left input `u` is a complete group
  `G_u` of `2^k` rows and whose right input `v` is a nonempty group `G_v` (rows following `G_u`). For an index with
  `H ∈ G_v` (so `H_k = 1`), the lower bits of `H` select row `H − 2^k ∈ G_u` in the left subtree, which is a full row
  (it precedes row `H`), so `u = x_{i − 2^{k+λ}}` and `v = x_i`: both can be set freely and the output is `o`.
  - `o`: by `0`/`1`: choose `x_i`. By `u`: `x_i = 1`, `u = 0`. By `¬u`: take `H ∈ G_u` (then `H_k = 0`, `o = u`,
    and `¬u ≠ u`). By `e`: `H ∈ G_u`, `x_i = 1` (`e = 0 ≠ 1`). By `¬e`: `H ∈ G_u`, `x_i = 0` (`¬e = 1 ≠ 0`).
  - `e`: with `H ∈ G_v`, `e = u ⊕ v` and `o = u ⊕ e`. By `0`: `u ≠ v` (then `o` becomes `u ≠ v`). By `1`: `u = v`.
    By `H_k` (= 1): `u = v`. By `¬H_k` (= 0): `u ≠ v`. By `¬d` (`≠ d = e`): any. By `d`: take an index in row
    `H' = H_v − 2^k ∈ G_u` with `l = 0`, where `H_v ∈ G_v` (row `H_v` has position `H_v·2^λ` since every row is
    nonempty); then `H'_k = 0`, `e = 0`, the right subtree's lower bits select row `H_v`, so `v = x_{H_v·2^λ}` and
    `u = x_i`; set `u = 1`, `v = 0`: `d = 1`, and replacing `e` by `d` turns `o` from 1 into 0.
  - `d`: with `H ∈ G_v`, `o = v` when `d = u ⊕ v`. By `0`: `u ≠ v` (output becomes `u`). By `1`: `u = v` (output
    becomes `¬u`). By `u`: `u = v = 1` (`d = 0 ≠ 1`). By `¬u`: `u = v = 0`. By `v`: `u = v = 1`. By `¬v`: `u = v = 0`.
- *Decoder gates.* Each decoder gate is `g = P ∧ Q` where `P`, `Q` are literals of minterms over two disjoint sets
  of low index bits, each taking both values; the replacements `a, ¬a, b, ¬b` are `P, ¬P, Q, ¬Q`. Since `P` and `Q`
  are independent functions of `l`, there is an `l` with `g = 1` (vs `0`), with `P = 0` (`g = 0` vs `1`, `¬P`),
  with `P = 1, Q = 0` (`g = 0` vs `P = 1`, and vs `¬Q = 1`) and with `P = 0, Q = 1` (`g = 0` vs `Q = 1`). Every
  value of `l` is valid in row 0, which is full (`R ≥ 2`). Now fix `H = 0`, a top minterm `L_b` that depends on `g`
  through a chain of decoder gates, and set the bits of `l` outside `g`'s set so that every other factor on that
  chain is 1; then `L_b = g` on these `l`. With the database `x = e_b` (row 0, position `b`) the output is
  `z_0 = L_b(l)`, so any change of `g` at such an `l` changes the output.

*No gate equals another existing wire.* The reviewer standard of §5 kind 3 also asks whether a gate's output equals
some other existing non-descendant wire, or its negation, on every valid execution. It never does. For a wire `g`,
let `supp(g)` be the set of database positions on which `g` depends over valid executions. Decoder gates and index
literals have empty support. A row AND `T_{a,b}` has support `{u}`. The OR-chain node `A_{a,k}` has support equal to
the first `k + 1` positions of row `a`. A MUX gate at level `k` whose inputs cover the row groups `G_u, G_v` has as
support every position of `G_u ∪ G_v` (shown by the executions used above). Two wires with different supports are
different functions. (1) Two different decoder minterms over the same or different bit sets differ at some `l`,
and a minterm over at least two bits differs from every single index literal and its negation. (2) The only
other wire with support `{u}` is the input `y_u`, and `T_{a,b} ≠ y_u` when `l ≠ b`. (3) No other wire has the
support of an OR-chain node: the OR nodes of one row have nested but distinct supports, and every MUX support is a
union of whole rows. (4) The three gates `d, e, o` of one MUX share a support, which no other MUX has (different
levels or groups give different row sets). They are distinct functions: for an index in `G_u`, `e = 0`, `o = u`
and `d = u ⊕ v`, and each of these can be made to differ from the others by choosing the database. (5) A negated
match is impossible too. On the all-zero database every gate with nonempty support outputs 0 for every index (the
ANDs, ORs, XORs and MUXes of zeros are 0), so it cannot be the negation of another wire with nonempty support. A
wire with empty support cannot be the negation of a data-dependent wire. Among empty-support wires, case (1)
applies to negations as well, since the complement of a minterm over at least two bits is 1 at more than one value
of those bits.

There are no NOT gates (so none is absorbable), no dead gates and no reads in the client. The mechanical check of
§4.4 confirms all of this exhaustively on small parameters.

### 4.4 Cost script and small-case test

`costs.py` builds the reconstruction circuit gate by gate (`build_select`, with a builder that folds constants and
merges identical gates exactly like `checkers/reference_circuits.py`). `small_case_test()`:

1. **Exhaustive function test** on 13 cases — all `(n0, λ)` in range with `λ ∈ {2, 3}`, `n0 ≤ 14`, and
   `(18, 4)` — over **every** database `x ∈ {0,1}^{n0}` and **every** index `i < n0` (5,451,008 executions,
   bit-sliced): the output equals `x_i`, the circuit has exactly `G_R(n0, λ)` gates (counted as the gates
   reachable from the output), and it has no NOT gate.
2. **Exhaustive kind-3 scan** on the same 13 cases: every gate is replaced in turn by `0`, `1`, `a`, `¬a`, `b`, `¬b`
   and the output is compared over all executions; every replacement changes the output somewhere (0 removable
   gates). (A stricter check of every gate against every other existing non-descendant wire and its negation, run
   during preparation over the same executions, also found no match.) These cases include last rows with `ρ = 2` and full last rows `ρ = 2^λ`.
3. **Pattern test** on 12 larger cases (`λ = 4, …, 7`): every index against the databases `0`, `1^{n0}`, `e_i`,
   `¬e_i` and 8 pseudo-random databases.
4. **Closed-form count check** on 2,520 parameter pairs (`λ = 2, …, 8`, many `n0` for each, and two `λ = 15`
   instances including `n0 ≡ 18944 (mod 2^15)` as at the listed point): built gate count `= G_R(n0, λ)`.

The rest of the theorem (`S_j`, `R_j`, `B_j`, `U_j`, `G_A,j`, `G_P,j`, `C_q,j`, `C_a,j`, `G_Q`) consists of the
closed forms of §0, which `costs.point()` evaluates literally. The circuit at the listed point (`n0 = 10^9`) has
about `2·10^9` gates and is not built; its count is the closed form proved in §4.3 and checked against the builder
above.

## 5. The cost theorem

Collecting §4: `S_j = h_j`, `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`, `G_A,j = G_P,j = 0`, `C_q,j = 0`, `C_a,j = h_j`,
`G_Q = 0`, `G_R` as in §0, perfect correctness and privacy. Since `h1 ≥ h2`, every maximum is attained by server 1:

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1.

## 6. Native point

One native point (pad conversion with `n0 = n = 10^9`, rules §5.1, no conversion overhead):

    n0 = 10^9, λ = 15:   h1 = h2 = 500,000,000,   R_j = B_j = ⌈5·10^8 / 32768⌉ = 15,259,
    R = ⌈10^9 / 2^15⌉ = 30,518,   ρ = 10^9 − 30,517·32,768 = 18,944,   Dec(15) = 33,236,
    G_R = 33,236 + 30,517·65,535 + 37,887 + 91,551 = 2,000,094,269.

Scored costs at `n = 10^9`:

| W | S | C | L | P |
|---|---|---|---|---|
| 500,006,912 | 500,000,000 | 500,000,000 | 2,000,094,269 | 500,000,000 |

Side conditions: `λ = 15 ≥ 2`, `n0 = 10^9 > 2^15`, `ρ = 18,944 ≥ 2`. Storage limits (§4.3):
`⌈n/2⌉ = 5·10^8 ≤ S = 5·10^8 ≤ 10^14`. All declared integers are far below `10^60`. `λ = 15` minimises `G_R` over
`λ` at this `n0`. No direct sums are nominated.

## 7. Relation to published work

- **Source.** Downloading the whole database is the trivial PIR scheme (Chor, Goldreich, Kushilevitz, Sudan,
  *Private Information Retrieval*, FOCS 1995 / J. ACM 1998). With two servers that need not store the same
  structure, splitting the database into two halves meets the storage floor `S ≥ ⌈n/2⌉` that rules §4.3 states as
  the information-theoretic lower limit (`S_1 + S_2 ≥ n`); this point attains it exactly, with zero preprocessing
  work and no queries.
- **Selector.** The client's `2n + O(√n)` multiplexer (decoder on the low index bits, one AND–OR row per value of
  the high bits, and a multiplexer tree over the rows) is the classical construction behind the
  `2n + Θ(√n)` circuit size of the storage-access function (Klein and Paterson, *Asymptotically optimal circuit for
  a storage access function*, IEEE Trans. Computers, 1980). It replaces the `3(n − 1)` gates of a plain mux tree.
- **What is new here.** The exact concrete accounting in this model (block reads, exact gate counts with
  constant folding, the irredundancy argument) and the choice of `λ`. No new mathematical claim is made.
