# Packed cubic components at one orthogonal-array clique address

> Written against `rules.md` revision 6.4, sections 2 to 8. Self-contained proof accompanying `costs.py`
> (standard library only). The base protocol is the two-server cubic partial-derivative scheme of Woodruff and
> Yekhanin [WY]. The idea of sharing symbol names globally across local records and cancelling repeated terms by
> parity is motivated by [CV2]; the construction here is derived, not a literal instance of those schedules. This construction adds an orthogonal-array table layout, d independent data components behind one
> shared query, and an exact compiled client index circuit. Every count below is an exact integer: `G_Q` and `G_R`
> are built gate by gate by `costs.py` at the emitted point; `S, B, R, U, G_A, G_P` are closed forms derived in
> section 3, which `small_case_test` builds and checks at small parameters on the same code path.

**What is certified at the emitted size (padding standard of rules section 5 item 3; details in section 8).**
- **Client query circuit (3,319 gates): full mode, output-level, exact; checkable here (`certify`).** No gate can
  be replaced by 0, 1, one of its inputs, any other existing wire of the query circuit, or a negation of these,
  without changing an output (second query or component flags) on some valid execution. Every candidate of every
  gate is refuted by an execution listed in `certificates/query-p0.txt` (5,056 valid indices). The repaired circuit
  equals the construction on all 1,002,373,120 valid indices (decision diagrams).
- **Reconstruction circuit (46,390 gates): full mode, output-level, by proof (Lemma R+).**
- **Server preprocessing and answer folds (G_P = 33,135,472,957,440 and G_A = 15,811,488 per server; not built at
  this size): full mode, output-level, by proof (Lemma S+).**

## 0. Theorem and emitted points

The theorem and all score claims are restricted to the **single tuple** (h,b,d,low_bits) = (21, 32, 23, 2), a=1, p=b.
The block width w is 32768. The binary field uses reduction mask 37 as checked in section 2.
The other parameter choices in the explanations and tests illustrate the algorithms only and are outside
the asserted domain. Put m = hb, T = b², N = C(h,3),
n₀ = d·N·b³, l = 2^low_bits, z = p/l, v = a·z, H = 2^(h−1) − 1 − (h−1) − C(h−1,2) and
Σ* = Σ_{j=0}^{h−1} (h−1−j)(2^j − 1 − j).

**Theorem.** The two-server protocol of sections 1–5 retrieves any bit of an n₀-bit database with perfect
correctness and perfect privacy (each server's view is independent of the index). Each server has

    S = (T·2^h − 1)·w + d·m,   B = R = T,   U = T·d·m,   G_A = (T − 1)·d·m,
    G_P = d·T·(2·m·H − Σ*),    C_q = m,   C_a = d·m,

and the client has `G_R = d(3m − 1) + d + (d − 1)` and `G_Q = I + 3(2l + 2z − 8 + [a>1]·v) + 2l + (5h − 14)(l + v) + 2m`,
where I is the number of live gates of the compiled rank circuit of section 4 after the documented repairs
of section 4.5 (procedure-defined: `costs.py` builds the circuit and counts it). No hints, no server coins.

The native point emitted at this size (all quantities per server, both servers identical):

| id | (h, b, d, low bits) | n₀ | S | B = R | U | G_A | G_P | C_q | C_a | G_Q | G_R |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| p0 | (21, 32, 23, 2) | 1,002,373,120 | 70,368,744,160,352 | 1,024 | 15,826,944 | 15,811,488 | 33,135,472,957,440 | 672 | 15,456 | 3,319 | 46,390 |

Scores under the checker's conversion (`depir_point`):

| point | conversion | W | S | C | L | P |
|---|---|---:|---:|---:|---:|---:|
| p0 | pad | 49,365,920 | 70,368,744,160,352 | 16,128 | 49,709 | 103,504,217,117,792 |

## 1. Protocol

**Labels.** There are h groups of b symbols; symbol `t = g·b + ℓ` has group `g` and letter `ℓ`. A label is a
set {i, j, k} of three symbols from three distinct groups; there are N·b³ labels. The database is d independent
components, one bit `x_{c,A}` per component c and label A, so n₀ = d·N·b³.

**Index order.** Write the index (below n₀) in binary. Its low `3·log₂p` bits are three offset fields of `log₂p`
bits, the field of role 0 (lowest group of the label) least significant. The remaining high integer
`R < d·N·a³` is, from most to least significant: the component c (intervals of length N·a³), the three block
numbers in base a (role 0 most significant), and the colex rank of the group triple (g₀ < g₁ < g₂ ordered by
(g₂, g₁, g₀)). The letter of role r is `block_r · p + offset_r` (power-of-two part fastest). This is a bijection
between [0, n₀) and (component, label); `costs.py:unrank` is the reference.

**Queries.** Let E be the m-bit indicator of the three symbols of the target label. The client draws m fair coins
Y, sends Y to server 1 and Y ⊕ E to server 2, and keeps E and the one-hot component indicator. Each query alone is
uniform on {0,1}^m whatever the index: **perfect privacy**.

**Answers.** For component c let `F_c(X) = Σ_A x_{c,A} Π_{i∈A} X_i` over GF(2). Each server returns the d·m first
partial derivatives `∂F_c/∂X_t` at its own query (section 2 computes them). **Reconstruction.** For each c the
client forms `Σ_t E_t (∂_t F_c(Y) ⊕ ∂_t F_c(Y ⊕ E))`. For a label {i,j,k} the coefficient of `x_{c,{i,j,k}}` is
the cyclic sum `Σ E_i (E_j Y_k ⊕ E_k Y_j ⊕ E_j E_k)`: the cross terms occur twice and cancel, leaving
`E_i E_j E_k`, which is 1 exactly for the target label. So the component sum is `x_{c,target}`; the client ANDs
it with the component flag and XORs over components: **perfect correctness**.

## 2. Orthogonal-array tiles

For each factor of b, a power of two `p` (polynomial basis, low coefficient first, reduced by the integer masks
`POLYNOMIALS`: 37, 67, 131 for 32, 64, 128 elements) or an odd prime `a` (integers mod a), use all pairs (u, v)
and the columns `u + c·v` for the field elements c in numeric order, followed by v; take the first h columns
(h ≤ factor + 1). For b = p·a take the direct product with the same column index in both factors and letter
`ℓ_p + p·ℓ_a`; tiles are listed in lexicographic order of (u, v) with u = u_p + p·u_a. Any two columns of a field
array form an invertible map of (u, v), so **every pair of symbols from different groups lies in exactly one of the
T = b² tiles** (strength two). `small_case_test` checks the field property of every mask, and strength two for every
pair of columns of the arrays of the emitted factors (32, 128, 32 and 13, 64 and 19) and of the small shapes.

A tile picks one symbol per group. Its h-bit key at a query q is the query bits of its symbols, group 0 least
significant. For component c and coordinate t, the row value at key K is the parity of `x_{c,{t,i,j}}` over all
unordered pairs {i, j} of selected tile symbols in groups other than t's. XOR over all tiles of the rows at the
query's keys gives exactly `∂_t F_c(q)`: each pair {i, j} occurs in exactly one tile and contributes `q_i q_j`.

## 3. Server: layout, reads, answer and preprocessing costs

**Storage and reads.** For each tile and key, concatenate the d rows of m bits (component order) into one record
of d·m ≤ w bits, stored at offset 0 of its own block, tiles then keys in order (block `T_index·2^h + K`). A read
takes the unmodified key plus the hardwired tile base; each answer coordinate is a fixed read wire. Positions
after d·m in each block are alignment gaps written zero and charged in S; the last block is truncated after its
last used position: `S = (T·2^h − 1)·w + d·m`, `B = R = T` (one read per tile, distinct blocks), every read wire
of the d·m used positions feeds a gate, so `U = T·d·m`. Removing a gap would move later records off their block
boundary.

**Answer fold.** For each of the d·m coordinates XOR the T read wires in tile order (a chain): `G_A = (T−1)·d·m`.

**Preprocessing.** Fix component c, tile and coordinate t; the h − 1 other groups are active. A selection S of
active groups has clique value C(S) (the row bit at any key selecting exactly S). C(S) = 0 for |S| ≤ 1 (a stored
zero, no gate); for |S| = 2 it is the raw database bit. For |S| ≥ 3 with highest group s:
`C(S) = C(S − s) ⊕ St(s, S − s)`, where the star `St(s, L)` is the parity of `x_{c,{t, sym_s, sym_l}}`, l ∈ L,
built as `St(s, L) = St(s, L − max L) ⊕ raw(s, max L)` for |L| ≥ 2 (a single leaf is raw). Gates are built in this
order with common gates built once: `costs.py:build_preprocess` keys every XOR by its exact data support (a set of
records) and reuses an existing gate with the same support. Per (component, tile, t) there are H nontrivial cliques
and H nontrivial stars (for each top group, the leaf sets of size ≥ 2 below it), 2H gates before sharing.

*Sharing.* A clique's support has a single symbol common to all its records (t), so cliques never coincide. A star
`St(s, L)` for coordinate t has the two common symbols t and sym_s; it coincides with the star for coordinate
sym_s whose centre is t exactly when t is the tile's symbol in its group and the leaves L lie below both groups
(both stars are then needed by the recursion and have identical supports). If the lesser of the two groups has
rank j there are h − 1 − j choices of the larger and 2^j − 1 − j leaf sets, per tile and component: Σ* shared
gates. No other coincidence or constant occurs (supports are nonempty and distinct). Hence
`G_P = d·T·(2·m·H − Σ*)`. `small_case_test` builds the preprocessing on the same code path at five small shapes
(prime-field, power-of-two and product arrays, d = 1, 2, 3) and checks the built count equals this closed form and
every stored row of every tile and key equals its definition for every basis database.

## 4. Client query circuit

**Rank circuit (procedure-defined, built).** `costs.py:rank_build` compiles the high integer R with a signed
canonical compiler: every proposed gate is annotated with a reduced ordered decision diagram over the input bits,
in which the input bits are replaced by zero outside the valid domain `0 ≤ R < d·N·a³` (so equality is decided
exactly on the valid domain); gates equal up to negation to a constant, an input or an earlier gate are reused,
negations are absorbed into two-input tables (table bit `2·left + right`). The procedures are: threshold `[R ≥ a]`
(start at the lowest set bit of a, then AND for one bits and OR for zero bits upward; out-of-range and zero bounds
fold); adjacent thresholds give interval flags by AND NOT; selected constants are ORs of flags combined in balanced
rounds; residues come from subtracting the selected interval start (borrow chain: half = XOR,
output = half XOR borrow, borrow' = (¬first ∧ second) ∨ (¬half ∧ borrow)). The rank circuit divides R into d
component intervals (flags kept), then a block intervals three times (flags kept), then decodes the colex ordinal:
for degree k = 3, 2, 1 the greatest position s with C(s, k) ≤ ordinal (k − 1 ≤ s < h + k − 3) by adjacent
thresholds, subtracting the selected C(s, k) for k > 1. The degree-k position flags are the group flags of role
k − 1. A direct-consumer bypass pass (each live gate whose every consumer is unchanged, on the valid domain, when the
gate is replaced by 0, one of its inputs or a negation, is bypassed; rounds repeat until none) then removes
redundant gates; this pass is part of the native construction. The emitted rank circuit is the live part after the
repairs of section 4.5; I is its gate count.

**E layer.** Let l = 2^low_bits, z = p/l, v = a·z. For each role decode the low part (low_bits bits) and the middle
part (log₂z bits) of its offset by full prefix trees: signed first bit, then two ANDs per prefix per further bit,
`2l − 4` and `2z − 4` gates (a single middle bit uses its two signed literals). If a > 1, AND each block flag with
each middle test (v high tests per role); if a = 1 the middle tests are the high tests. A group has 1, 2 or 3
possible roles (group 0 and h−1 one, groups 1 and h−2 two, the h−4 others three). For a group with one role, AND
the group-role flag with each low test and keep the high tests unguarded; otherwise for each low test and each high
test OR, in role order, the ANDs of the group-role flag with that role's test. Then `E_{g,ℓ} = H_{g,j} ∧ L_{g,i}`
for the letter ℓ = j·l + i, and the second query is `Y_t ⊕ E_t`. Counting gives

    G_Q = I + 3(2l − 4 + 2z − 4 + [a>1]·v) + 2l + (5h − 14)(l + v) + 2m.

`costs.py` builds this circuit at the emitted point, asserts the built count equals this expression with I the live
rank gates, and `small_case_test` evaluates the whole circuit on **every** valid index of three small shapes
(81,920, 163,840 and 276,480 indices; a = 1 and a = 3; middle tree and single bit; one, two and three roles; with
and without a repair), comparing E and the component flags with the definition.

**Physical state between query and reconstruction.** At this tuple the physical wires stored by
the client are the positive E outputs and the underlying (unsigned) wires of the d component literals.
Only literal zero is negative: the stored bit at component zero is 1 XOR [c=0], and the other bits
are the logical flags themselves. These signs are fixed by the public circuit. Nothing in the client
requires an inverter or a decoded component input. On the first component the AND gate receiving the
component sum and stored bit uses the table (0,0,1,0) in input order 00,01,10,11. It computes the
first input AND NOT the second. All others use (0,0,0,1). In costs.py, point checks the signs
of build_query, passes these physical state literals to build_reconstruction and asserts the actual
absorbed tables produced by Net.gate, 4 and 8 respectively. The retained unsigned wire and its logical
literal differ by a fixed bit, so disagreement of either representation is exactly disagreement of
the other. This preserves the query certificate and the all-wire reconstruction argument, which tests
both polarities. Queries sent over the network are unsigned. Neither gate count changes.

**Parameter class with known padding (not emitted).** If v = 2, the two guarded high tests of a group are
complementary wherever they are observable (exactly one role flag is set when the group is in the label, and both
tests are unobserved otherwise), so one is replaceable by the negation of the other. The emitted points have
v ≥ 8 and are not in this class; the small test shapes have v ≥ 4. The exact all-wire decision of section 8 finds
no E-layer replacement at the emitted point.

### 4.5 Documented repairs

At p0 = (21, 32, 23, 2) the construction as first written (bypass-pruned rank circuit, I = 831, G_Q = 3,323)
contained padding under the all-wire rule. An exact decision procedure over every valid index (not part of this
submission) found the removable gates. They were removed one at a time (the removable gate nearest the outputs
first), dead gates were dropped, and everything was decided again until no gate was removable:

1. rank gate 778 (an OR of the constant selection in the degree-2 colex stage) → existing wire 707 (an OR of a
   degree-2 threshold chain); one upstream gate loses its last consumer: 3,323 → 3,321;
2. rank gate 780 (an OR of the same selection) → existing wire 779: 3,321 → 3,320;
3. rank gate 253 (an OR of a threshold chain in the component division) → existing wire 252: 3,320 → 3,319.

In each case the replaced gate and the wire agree on every valid index where the gate is observable. `REPAIRS` in
`costs.py` lists exactly these substitutions (gate → wire, applied in order to the rank circuit); `costs.py` builds
the repaired circuit and counts I = 827 live rank gates, G_Q = 3,319 = I + 3(2·4 + 2·8 − 8) + 2·4 + 91·12 + 2·672.
W, S, C and P are unchanged; L drops by 4, from 49,713 to 49,709. What this submission checks (`certify`,
section 8): the repaired circuit computes the construction's outputs on every valid index, and none of its gates
is removable.

## 5. Reconstruction

For each component c and coordinate t: `D = A1 ⊕ A2`, `G = D ∧ E_t`; XOR the G's in coordinate order
(m − 1 gates); AND with the component flag; XOR the d component terms in order:
`G_R = d(3m − 1) + d + (d − 1)`, built by `costs.py` at the emitted point. With honest answers the component sum is
`x_{c,target}` (section 1).

## 6. Small-case tests and branch coverage

`python3 -I -B costs.py` with stdin `{"mode": "small_case_test", "k": 9}` runs, in about 29 s and
173 MB:

1. field certificates for every polynomial mask (2 generates every nonzero element) and primality of 3, 5, 13, 19;
2. the rank circuit on every valid high index of (h, a, d) = (6, 1, 3), (6, 3, 4), (7, 5, 2);
3. the whole query circuit on every valid index of (5, 16, 2, 2), (6, 16, 2, 2) (with its repair) and (5, 24, 2, 2),
   built count = closed form;
4. the server preprocessing at (4,3,2), (5,4,2), (4,12,1), (5,8,2), (4,3,3): built `G_P` = closed form, every stored
   row of every tile and key equal to its definition for every basis database, strength two;
5. the whole protocol at (4,3,2) and (4,3,3): every index × every mask × every basis database (by linearity, all
   databases): built preprocessing, reads at both keys, built answer folds (count = `G_A`) and the built
   reconstruction circuit (count = `G_R`) return exactly the target bit (191,102,976 and 429,981,696
   index–mask–record triples);
6. strength two for the arrays of every emitted factor.

Branch coverage (exhaustive firings in `small_case_test`; firings in the construction of the emitted point):

| branch | exhaustive firings | emitted-point firings |
|---|---:|---:|
| array: power-of-two field only | 8 | 1 |
| array: prime field only | 8 | 0 |
| array: product of both | 2 | 0 |
| block digits trivial (a = 1) | 6 | 6 |
| block flags combined with middle tests (a > 1) | 3 | 0 |
| clique extended by its highest star | 36,797 | 1 |
| clique of two selected symbols is a raw record | 148,109 | 1 |
| group with 1 possible role | 6 | 4 |
| group with 2 possible roles | 6 | 4 |
| group with 3 possible roles | 4 | 34 |
| middle digit: prefix tree | 6 | 6 |
| middle digit: single signed bit | 3 | 0 |
| rank bypass round applied | 2 | 2 |
| rank repair substitution applied | 1 | 6 |
| setup value shared (star swap) | 1,199 | 1 |

## 7. Exact cost replay

`{"mode": "size", "k": 9}` builds G_Q and G_R and prints, per point, n₀, the eight per-server quantities (S, R, B, U, G_A, G_P, C_q, C_a) and G_Q, G_R exactly as in section 0, and the five scores W, S, C, L, P of every conversion used at this size computed from them (about 2 s). They equal the track checker `depir_point` output in section 0.

## 8. Padding (rules section 5 item 3): what is certified, and how

Terms. *Restricted* means replacement of a counted gate by 0, 1, one of its own inputs or a negated input;
*full* (all-wire) adds every other existing non-descendant wire of the same circuit and its negation (negations
only where they can be absorbed, i.e. not for a circuit output). *Output-level* means the replacement is compared
at the circuit outputs over valid executions. A *refutation* is one concrete valid execution on which the
replacement changes an output; it decides non-removability exactly.

- **Client query circuit (3,319 gates): full mode, output-level, exact; checkable here (`certify`).** No gate can
  be replaced by 0, 1, one of its inputs, any other existing wire of the query circuit, or a negation of these,
  without changing an output (second query or component flags) on some valid execution. Every candidate of every
  gate is refuted by an execution listed in `certificates/query-p0.txt` (5,056 valid indices). The repaired circuit
  equals the construction on all 1,002,373,120 valid indices (decision diagrams).
- **Reconstruction circuit (46,390 gates): full mode, output-level, by proof (Lemma R+).**
- **Server preprocessing and answer folds (G_P = 33,135,472,957,440 and G_A = 15,811,488 per server; not built at
  this size): full mode, output-level, by proof (Lemma S+).**

**Query circuit: `certify` (checkable here).** `{"mode": "certify", "k": 9}` (about 13 s;
measured peak 401–421 MB, 78–82% of the 512 MiB limit) does two things for each emitted point. (a) It builds the native construction and the repaired
circuit (section 4.5) and evaluates both on canonical decision diagrams over all index bits, inputs masked to the
valid domain. It asserts that every E bit and every component flag has the same diagram, so the repaired circuit
computes the construction's outputs on **every** valid index. (b) It evaluates the repaired circuit on the
executions listed in `certificates/query-p<i>.txt`: valid indices, with coins `Random(x·2654435761 + 12345)` of
each index x (any coins are valid). For every counted gate it computes on which executions complementing the gate
changes an output (second query or component flag). It then asserts that each replacement candidate differs from
the gate on one of those executions. The candidates are 0, 1, both inputs, their negations, every other existing
non-descendant wire of the query circuit, and (for gates that are not outputs) their negations. The
second-query XOR gates are outputs and depend on their own coin, so they are covered by the same test.

**Lemma R+ (all wires of reconstruction, honest executions, emitted parameters).** Fix the component c
of the target and let A range over all target labels. Write E for its indicator. In component c put
D_t = A1_t ⊕ A2_t for the two answer bits' difference and G_t = E_t D_t. Every G and every
coordinate-chain gate is observed at the final output on this entire domain: there is just one path through
XORs and the true component mask. D_t is observed on the subdomain t in A. Distinguishing a candidate
on the stated observation domain suffices even when the candidate is an ancestor, since it is unchanged.
All data wires vanish at database zero, disposing of complements of data wires. Data-independent wires
(and their complements) cannot match a function that varies with the database at a fixed index and coins.
Other components' data are independent.

For nonempty coordinate set Z put H_Z = XOR of G_t for t in Z. This covers singletons G_t and all prefixes.
At Y = 0 on the database with just record (c,A) set, H_Z is the parity of |Z intersect A|. These signatures
are injective, including the empty set: if a bit vector sums to zero on all legal triples, comparison of
triples with two fixed groups shows that every group is constant, comparison with two common groups shows
all groups have the same constant, and three copies force it to zero. Thus every H_Z is nonzero and differs
from every other such wire. Each answer input has a quadratic term in Y on a single record containing
its coordinate, whereas D and H have degree at most one (the same quadratic cancels in D). D_j differs
from every H_Z: take A avoiding j and a record {j,i,k} with just i in A, choosing k outside A. D_j = Y_k
and all G vanish on this database. With c selected, any component-output sum containing c descends from
the H gate being tested, and any such sum excluding c is zero.

For D_t on t in A, a singleton target record gives 1 at Y = 0 and the zero database gives 0.
D_j for j different from t is distinguished by choosing A containing t but avoiding j and using that
same singleton target record. Any non-descendant H_Z omits t. Choose the other two symbols of A in
distinct groups other than t's, with equal Z membership (at least three groups are available). On the
singleton target at Y = 0 the H value is zero. The quadratic distinction from answer inputs still applies.
Finally the component masks and their output XOR prefixes are observed on all executions. A nonempty
set of components yields the target bit exactly when the selected component is in the set, and zero
otherwise. Different sets thus differ, and no earlier data wire can equal such a function: earlier wires
ignore the component choice when the label, database and Y are held fixed. For the full set one can
vary the target component bit independently of any earlier wire's single data component (d ≥ 2).
This exhausts the reconstruction circuit, including its inputs.

**Lemma S+ (all wires of each server circuit).** Preprocessing computes linear forms in the native
database. Every counted support has size at least two, and section 3 merges equal supports globally.
Indeed a clique fixes t by intersection, then two other symbols fix the tile. A star fixes an unordered
pair of common symbols; two distinct leaves determine the tile, leaving just the possible interchange
already counted. Distinct supports are separated by one database basis vector and complements by zero.
Each clique gate drives a stored bit directly. Each star occurs in the stored clique on its centre and
leaves with coefficient one, since the other summand uses only leaf pairs. Thus any replacement changing
a gate changes a stored output. It can even be observed through decoding: choose the query selecting
exactly these groups in this tile, omitting the group of t, and a target containing t in that component.
A shared star cannot then affect its other coordinate's selected row (that would require t's group).
All uses stay within this tile and component. At the selected row the other summand contains no centre
edge of this star, so the change propagates once. Either server's query can be prescribed freely.

For answering, fix any target containing t in component c; the server query q still ranges freely.
Each data wire for (c,t) is a sum over a nonempty tile set J, a singleton read or a chain prefix, of
monomials x_{c,{t,i,j}} q_i q_j for pairs i,j in its tiles outside t's group. These multilinear polynomials
are distinct and nonzero. Each tile contributes a pair, the pair recovers the unique tile and its
monomial recovers c and t. Equivalently one isolates a term by setting one record and just two query bits.
No query-only wire or constant suffices, and zero data exclude complementary data wires. This covers
every useful read position as well as every fold gate; unused alignment outputs are zero. Every fold
change propagates once to its answer bit and thence to decoding for this choice of target. Removing an
entire read cannot preserve the answer vector either: for any one of its useful coordinates the
corresponding answer chain needs that wire, with all its later prefixes descendants, and no remaining
independent wire equal to it. The same distinctions show no duplicate answer positions. Each query
position can affect a derivative on a basis record; query positions are independent fair bits, and every
answer bit is used on targets containing its symbol in its component. Thus none of these arguments
relies on sampling or on assuming a random database.

## 9. Reproduction

```
echo '{"mode": "size", "k": 9}' | python3 -I -B costs.py
echo '{"mode": "small_case_test", "k": 9}' | python3 -I -B costs.py
echo '{"mode": "certify", "k": 9}' | python3 -I -B costs.py
```

`certify` reads `certificates/query-p<i>.txt` (plain text, one valid index per line).

## References

- [WY] D. P. Woodruff and S. Yekhanin, “A geometric approach to information-theoretic private information retrieval”, Proceedings of the 20th Annual IEEE Conference on Computational Complexity (CCC 2005), pp. 275–284; journal version SIAM J. Comput. 37(4):1046–1056, 2007.
- [CV2] Motivation only: the public Complexity v2 submissions #133–#138 (iterated exchanges, aligned ladders and seam matching, with their short-message companions), #141 (indexed punctured Boolean layer) and #149 (density-77 indexed Boolean layer). Their ideas used here: share names globally across local records and cancel by parity.
