# Compacted finite differences at degree 7: W = 88,427,972 within S ≤ 4n (n = 10^9)

> Written against `rules.md` revision 6.4, sections 2 to 8, including the automatic conversions of §5.3. Every
> quantity below is an exact value for the circuits described. `costs.py` evaluates both cost theorems and lists
> the seven native points and the four nominated direct sums. Every result used is proved here; no prior result is
> relied on. Earlier submissions by the same solver are declared as dependencies only for provenance, because text
> and code are reused from them (§III.2).
>
> **Structure.**
>
> - **Part I**: **compacted finite differences**, now with degree `D = 7` instances.
>   - It uses the finite-difference PIR of Henzinger and Ragavan with 4 KiB records, as in the challenge starter
>     (degree-`D` homogeneous polynomials over `m` variables, `w = 32768` bit-sliced copies). The query circuit is
>     the starter's, pruned exactly.
>   - Each server stores only the blocks of points `y` with `|y| ≥ D`, in rank order. The other `V(m, D−1)`
>     evaluations are identically zero, so they are not stored.
>   - Each read address is a rank computed by an exactly pruned address circuit.
>   - The client masks out the blocks of reads whose point is light, using heaviness predicates.
>   - **New in this submission:**
>     - the listed instance `(m, D) = (15, 7)` (576 reads, a 187,727-gate address circuit), and `(13, 5)`;
>     - the address and heaviness circuits are built from one exactly pruned *template* per read, instantiated
>       for every read with functional hashing (§I.4.2(c));
>     - columns are stored implicitly, as translations of template columns, so the exact pruning and all
>       tests fit in 512 MB at `m = 15`.
>   - Compaction cuts storage by 30.4% at `(15, 7)` and 13.3% at `(13, 5)`, at a server-work cost below 1%.
> - **Part II** is the split full download: each server stores one half of the database. It has two listed
>   instances.
> - **Part III** nominates four direct sums (rules §5.3).
>
> The **headline candidate** is the direct sum `(cm15D7, 4, cm13D5, 4)`, which lies within `S ≤ 4n`:
> W = 88,427,972, S = 3,921,412,096, C = 87,556,124, L = 350,910,503 and P = 22,762,749,952.
> This is 19.3% below the best `W` within `4n` known to me, 109,588,477 (submission 510298a1, the `D = 5`
> version of this construction).
>
> The other three nominations re-list those of 510298a1. Their `W` is slightly lower here, because the new
> template construction gives smaller address circuits at `(10, 5)`, `(11, 5)` and `(12, 5)`. They are not
> claimed as new records.
>
> | nomination | budget | W | S |
> |---|---|---:|---:|
> | `(cm11D5, 13, cm12D5, 31)` | `S ≤ 4n` | 109,587,647 | 3,987,210,240 |
> | `(cm10D5, 89, sd_n265079296_l14, 1)` | `S ≤ 2n` | 296,553,980 | 1,993,172,224 |
> | `(cm10D5, 29, sd_n760531456_l15, 1)` | `S ≤ n` | 433,713,260 | 986,539,264 |

---

# Part I — Compacted finite differences with 4 KiB records

**Notation.**
- `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
- `V(m, r) = Σ_{s=0..r} C(m, s)` and `[m] = {0, …, m−1}`.
- For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector, `int(x) = Σ_p x_p 2^p`, and `|y|` is the Hamming weight.
- A point `y ∈ {0,1}^m` is **heavy** if `|y| ≥ D` and **light** otherwise, and `N_H = Σ_{s=D..m} C(m, s)` is the
  number of heavy points.
- All arithmetic on bits is over F₂; ⊕ is XOR. A literal is a wire or its negation.

## I.0. The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd and `3 ≤ D ≤ m/2`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy. Its circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·N_H` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `A(m, D)` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + 2·H(m, D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)).

`Q(m, D)`, `A(m, D)` and `H(m, D)` are **procedure-defined counts** (rules §3, §8). Each is the number of gates of a
circuit that a stated deterministic procedure builds, computed exactly by `costs.py`:
- `Q` is the starter's query circuit followed by an exact pruning of its unranking block (§I.4.3, `costs.cf_Q`);
- `A` is the pruned address circuit (§I.4.2, `costs.cf_GA`);
- `H` is the pruned heaviness circuit (§I.4.4, `costs.cf_H`).

Hence the scored costs are:

    W = w·V(m, r) + A(m, D),      S = w·N_H,      C = m + w·V(m, r),
    L = Q(m, D) + G_R,             P = w·N_H + w·Z(m, D),

with error bounds `ε_c = ε_p = 0` (perfect).

## I.1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires.
- Its low 15 bits are the copy number `c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`.
  Because `w = 2^15`, both are wiring.
- The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order. That is the unique `S = {c_1 < … < c_D}` with
  `s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c` has one coefficient `a^c_T = x_{w·rank(T) + c}` for each
`D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

Every monomial has degree `D`, so **`f_c(y) = 0` for every light `y`** and every database.

**Rank address.** For every `y ∈ {0,1}^m`, heavy or light, put

    α(y) = #{ y' heavy : int(y') < int(y) }.

`α` is a bijection from the heavy points onto `[0, N_H)`, increasing in `int(y)`. For a light `y` the point `1^m`
is heavy and larger, so `α(y) ∈ [0, N_H)` too.

**Stored structure (both servers identical).** For every heavy `y`, block number `α(y)` holds the `w` bits
`f_0(y), …, f_{w−1}(y)`, with bit `c` of the block equal to `f_c(y)`. So `S_j = w·N_H`, and every block is one
record. Light points are not stored.

**Query.** The client:
- computes the membership vector `v = 1_S` from `s`;
- draws `z` uniformly from `{0,1}^m` (m fair coins);
- sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2;
- keeps `v`, `c`, `q_1` and `q_2` as its state (wiring).

**Answer.** Server `j` receives `q_j`. For each set `E ⊆ [m]` with `|E| ≤ r`, in a fixed public order (by size, then
lexicographically), it reads block `α(q_j ⊕ 1_E)` and sends it. The answer is these `V(m, r)` blocks in order,
`w·V(m, r)` bits.
- When `q_j ⊕ 1_E` is heavy, the block is `f(q_j ⊕ 1_E)`.
- When it is light, the block is that of another heavy point. The client discards it (below).

**Reconstruction.** For every listed `E` and each server `j`, the client forms:
- the subset predicate `π_E = [E ⊆ S]`;
- the heaviness predicate `h_{j,E} = [|q_j ⊕ 1_E| ≥ D]`;
- the mask `μ_{j,E} = π_E ∧ h_{j,E}`.

It XORs, bitwise over the `w` positions, all blocks (from both servers) whose mask is 1, and outputs bit `c` of the
result.

## I.2. Correctness

Fix the database, the index (so `c` and `S`, `|S| = D`) and `z`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`.
- If some `p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`. `g` does not depend on coordinate `p`, so the two terms
  are equal and cancel.
- Otherwise `S ⊆ T`, and as `|S| = |T|`, `T = S`. Then the sum factors as
  `Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2.** The blocks the client XORs are exactly `f(z ⊕ 1_U)` for each `U ⊆ S` with `z ⊕ 1_U` heavy, each once.

*Proof.* Take the blocks with `π_E = 1`, i.e. `E ⊆ S`:
- From server 1, the block for `E` is read at point `y = z ⊕ 1_E`. This covers every `U ⊆ S` with `|U| ≤ r`.
- From server 2, the block for `E` is read at point `y = z ⊕ 1_S ⊕ 1_E = z ⊕ 1_{S \ E}`. This covers every
  `U = S \ E` with `|U| = D − |E| ≥ r + 1`.

Since `D = 2r + 1`, every `U ⊆ S` has exactly one of `|U| ≤ r` and `|U| ≥ r + 1`, and different `E` on the same
server give different `U`. For each such read, the mask also requires `h_{j,E} = [|y| ≥ D] = 1`, that is, `y`
heavy. Then the block read is block `α(y)`, which holds `f(y)`. ∎

**Correctness.** The light points `z ⊕ 1_U` that Lemma 2 leaves out have `f(z ⊕ 1_U) = 0`. So the client's XOR is
`⊕_{U ⊆ S} f(z ⊕ 1_U)`, and bit `c` of it is `a^c_S = x_i` by Lemma 1. This holds for every database, index and
coin string, so correctness is perfect.

## I.3. Privacy

Server `j`'s view is its structure `DS_j`, a fixed function of the database, and the query `q_j`. The addresses it
reads (`α(q_j ⊕ 1_E)`) and the answer it sends are deterministic functions of these two, and servers use no coins.

`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database and
every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

## I.4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3). The
gate builder (`Circuit.gate`, the starter's) folds constants and degenerate tables and merges identical gates, as
`checkers/reference_circuits.py` does.

### I.4.1 Preprocessing: `G_P,j = w·Z(m, D)`

The circuit computes `f_c` at every point by a subset zeta transform:
1. Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant).
2. For `p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`.

At the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

**Gate count.** A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a
constant.
- Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates
  `p, …, m−1` and lie inside `y` below `p`.
- So, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`, `F(y)` is non-constant iff `t ≤ D` and
  `a ≥ D − t`.
- Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight `t − 1`, same lower
  part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`.
- Count the upper part (`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of
  weight at least `D − t + 1`. This gives `Z(m, D)` charged gates per copy.

Their input pairs are distinct, so no two gates merge. The `w` copies are independent, giving `w·Z(m, D)`.

**Compaction.** After the last step (`p = m`: `t = 0`), `F(y)` is non-constant exactly when `a = |y| ≥ D`, so the
heavy points are exactly the non-constant outputs. Every light `F(y)` is the constant 0 at every stage, and every
gate above has only heavy points as operands. The compaction therefore removes no gate and adds none: it only
places bit `c` of `F(y)`, for every heavy `y`, at position `w·α(y) + c` (wiring).

Every stored bit is a gate output, or for `|y| = D` an input wire, and every stored block is read on some execution
(§I.4.5). So `G_P,j = w·Z(m, D)` and `S_j = w·N_H`.

### I.4.2 Answer: `G_A,j = A(m, D)`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

There are `V(m, r)` read nodes, one per `E`, in the answer order, each with constant base 0. The read for `E` has
address `α(q_j ⊕ 1_E)` on `width = bitlen(N_H − 1)` bits. The answer is the concatenation of the read outputs, which
is wiring. The only gates are the **address circuit**, which computes all `V(m, r)` addresses from the `m` query
bits.

**(a) Rank formula.** For every `y`,

    α(y) = Σ_{j : y_j = 1} N(j, D − c_j(y)),   c_j(y) = #{p > j : y_p = 1},   N(j, d) = #{u ∈ {0,1}^j : |u| ≥ d}

with `N(j, d) = Σ_{s = max(d, 0)..j} C(j, s)`.

*Proof.* `int(y') < int(y)` iff, at the highest coordinate `j` where they differ, `y_j = 1` and `y'_j = 0`. For that
`j`, such a `y'` agrees with `y` above `j` (`c_j(y)` ones), has a 0 at `j`, and has an arbitrary `u ∈ {0,1}^j`
below. It is heavy iff `c_j(y) + |u| ≥ D`. Summing over `j` gives the formula. ∎

**(b) Construction for one read** (`cf_address(h, y, m, D, width)`, with `y` the literals of `q_j ⊕ 1_E`: `¬q_p`
for `p ∈ E`, `q_p` otherwise).
- *Thermometer.* `T_0 = 1` and `T_k = [c_j(y) ≥ k]` for `k = 1, …, D`. These are constants 0 before the first
  step.
- *Scan.* For `j = m−1` down to `0`:
  1. For `k = 0, …, D−1`, put `sel = y_j ∧ T_k ∧ ¬T_{k+1}` (two AND gates). If `K = N(j, D−k) > 0` and `sel` is
     not constant, add `sel·K` to the accumulator `acc`.
  2. Put `sel = y_j ∧ T_D`. If it is not constant, add `sel·2^j` (`N(j, 0) = 2^j`). In both steps the test "not
     constant" skips only `sel ≡ 0`: `sel` always has the factor `y_j`, so `sel ≡ 1` never occurs.
  3. Update `T_k ← T_k ∨ (T_{k−1} ∧ y_j)` for `k = 1, …, D`, all computed from the old values.
- *Adding.* Adding `sel·K` is a ripple-carry adder on `width` bits (`cf_add_const_gated`). With `k_b = sel` if bit
  `b` of `K` is 1, and `k_b = 0` otherwise:
  - `x = a_b ⊕ k_b`, `sum_b = x ⊕ carry`, `carry' = (a_b ∧ k_b) ∨ (carry ∧ x)`;
  - `carry = 0` at `b = 0`, and the final carry is dropped.
  - The sum never exceeds `N_H − 1 < 2^width`, so nothing is lost.
- *Output.* After `j = 0`, `acc` holds `α(y)` by (a). It is zero-extended to `width` bits.

**(c) Template, instantiation and functional hashing** (`cf_template`, `cf_instantiate_translated`).
1. **Template.** The address circuit of *one* read, `cf_address(h, y, m, D, width)` on `m` fresh input wires `y`,
   is built with functional hashing (`CFHash`, below) and pruned exactly by the procedure of (d) over all `2^m`
   inputs (`cf_prune`). Call the result the template. Its output literals compute `α(y)`, by (a), (b) and the
   soundness lemma of (d).
2. **Instantiation.** For every `E` in read order, the template is copied onto the literals `y = q ⊕ 1_E` (`¬q_p`
   for `p ∈ E`, `q_p` otherwise) of the shared `m` query wires: each template gate, in increasing node number, is
   requested as the same two-input function of the instantiated literals of its two input literals. A requested
   gate is built only if functional hashing does not return an existing literal.
3. **Functional hashing.** When a two-input function of two literals is requested, its column (its value on all
   `2^m` queries) is determined first. If that column is constant, or equals the column of an existing wire or its
   complement, no gate is built and that literal is returned. Otherwise one gate is built, absorbing the literal
   polarities into its truth table (`cf_lg`). A negated result is used as a negative literal, so no NOT gate is ever
   reachable.

By induction over the instantiation, every wire built for read `E` from template gate `v` computes
`q ↦ v(q ⊕ 1_E)`, so the outputs of read `E` compute `α(q ⊕ 1_E)`. Functional hashing never changes a function:
it returns a literal with the same column.

*Implicit columns* (`CFTranslatedColumns`). Storing every column explicitly needs `2^m` bits (4 KiB at `m = 15`)
per wire, for each of the 187,968 wires at `(15, 7)`, plus the hash keys. Our explicit-column build peaked at about
1.7 GB, far above the 512 MB sandbox. The program instead stores, for every built wire, the triple (template wire `v`, mask `e = int(1_E)`,
polarity). Its column is recomputed on demand: the template column of `v` with its lanes permuted by `x ↦ x ⊕ e`
(one swap of lane blocks per bit of `e`), complemented if the polarity is negative. Hash lookups go through a hash
of the canonical column `min(t, ¬t)`, and a hit is accepted only after an exact comparison of the recomputed
columns. Before computing a column, the program also looks for an existing gate with the same canonical truth table
and input wires (`_cf_struct_probe`, the key under which `Circuit.gate` would merge it). Every gate is built only
after a hashing miss, so such a gate is the unique wire with the requested column, and hashing would return the
same literal. Both are implementations of step 3, not different rules. The small-case test asserts that it builds
exactly the circuit (node list and output literals) of `_cf_instantiate_explicit`, which keeps explicit columns, at
every case of `CF_CASES` (§I.4.6).

**(d) Exact greedy pruning** (`cf_prune`). The procedure is stated for a circuit with a set `X` of executions
(input assignments), given as bit-sliced columns, and a list `O` of output literals.
- For the address template, `X` is all `y ∈ {0,1}^m` and `O` is its `width` output literals. For the instantiated
  address circuit, `X` is all `q ∈ {0,1}^m` (every query is valid), and `O` is the `V(m, r)·width` address
  literals.
- The same procedure is used for the heaviness template and circuit (§I.4.4) and the query circuit's unranking
  block (§I.4.3).

*Definitions.*
- A *literal* is a constant, a wire, or a negated wire. Every gate has two input literals; outputs are literals.
- The *column* of a wire is its value on every execution in `X`.
- `C[g ← ℓ]` is the circuit with every use of the gate `g`, as an input literal of another gate or as an output
  literal, replaced by the literal `ℓ` (polarities composed). A replacement `ℓ` is *acceptable* if `C[g ← ℓ]` has
  the same output columns as `C`.

Repeat until a pass applies nothing:
1. **Greedy pass** (`cf_greedy_pass`). The *live* wires are the input wires and the gates reachable from `O` at the
   start of the pass that have not been replaced. Visit the gates `g` in increasing node number, skipping `g` if it
   has been replaced or if no live gate and no output literal uses it. With `a`, `b` the current input literals of
   `g`:
   - **Simple replacements.** Try `0`, `1`, `a`, `¬a`, `b`, `¬b` in this order, and apply the first acceptable one:
     `C ← C[g ← ℓ]`.
   - **Equal wire.** If none is acceptable, take the smallest live wire `u < g` whose column equals the column of
     `g` or its complement. If there is one, apply `ℓ = u` or `ℓ = ¬u` respectively. This is always acceptable,
     because every consumer then receives the same column as before.
2. **Rebuild** (`cf_rebuild`). Copy the part of the circuit that feeds the current output literals into a fresh
   circuit, in topological order, with constant folding and merging of identical gates re-applied. Folding and
   merging preserve every wire's function.

**Lemma (soundness, for every `(m, D)` and every circuit built by the procedures of this part).** The circuit
returned by `cf_prune` has, on every execution in `X`, the same output values as the circuit it was given. In
particular, the pruned address circuit computes exactly `α(q ⊕ 1_E)` for every `E` and every `q`, at every `(m, D)`
in the theorem's range. The procedure terminates.

*Proof.* Two invariants hold throughout a pass.
- **(T) Topological numbering.** Every input literal of every live gate is a constant or a wire numbered below that
  gate.
  - It holds at the start of a pass, because every circuit here is built, and rebuilt, by creating each gate after
    its inputs.
  - An applied literal `ℓ` is a constant, one of `g`'s input literals (numbered below `g` by (T)), or a wire
    `u < g`. The gates whose literals change are `g`'s consumers, all numbered above `g` by (T). So (T) is
    preserved.
  - In particular `ℓ` is never `g` or a descendant of `g`, so no cycle is created.
- **(O) Outputs preserved.** The output columns of the current circuit equal those at the start of `cf_prune`. Every
  applied replacement is acceptable, by its definition or (for the equal-wire step) by the remark above. Rebuild
  preserves functions.

The program decides acceptability incrementally, and this computes exactly the definition.
- Lanes are independent: the column of a wire is its value on each execution separately, and every gate acts
  lane by lane. Let `δ_ℓ` be the set of lanes where the column of `ℓ` differs from that of `g`. On a lane outside
  `δ_ℓ`, `C[g ← ℓ]` and `C` agree on every wire. On a lane in `δ_ℓ`, `g`'s value in `C[g ← ℓ]` is the complement of
  its value in `C`, so every wire of `C[g ← ℓ]` there has the value it has when `g` alone is forced to its
  complement.
- So the program computes one set `obs`: the lanes on which forcing `g` to its complement changes some wire
  referenced by a current output literal. It sets `g`'s column to its complement and re-evaluates the consumers of
  changed wires from a heap in increasing node number. By (T) each such gate is evaluated after all of its changed
  inputs, so every computed column is that of the forced circuit. Then `ℓ` is acceptable iff `δ_ℓ ∩ obs = ∅`.
- Candidates are judged in the order `0, 1, a, ¬a, b, ¬b`. A candidate with `δ_ℓ = ∅` is acceptable, and only the
  candidates before the first such one need `obs`. The propagation stops as soon as every one of them meets `obs`
  (none is acceptable). If `g` itself is referenced by an output literal, a candidate with `δ_ℓ ≠ ∅` is not
  acceptable.
- When `g` is referenced by an output literal, that literal is re-pointed to `ℓ` at the moment `g` is replaced.
  So the set of observed wires is always that of the current output literals: observability is transferred to the
  replacement wire.
- A forced value is dropped from memory once all its consumers have been evaluated. This changes no result.

The implicit-column variant (`cf_greedy_pass_translated`, `cf_rebuild_translated`, `cf_prune_translated`) runs
the same steps in the same order. It reads columns from the store of (c) and records an explicit column for every
wire whose column an applied replacement changes. On rebuild, each new wire takes the stored column of the old
wire it copies (§I.4.6 asserts identical results with the explicit variant).

*Current columns.* After `g` is visited, no wire numbered at or below `g` changes its column again. Later
replacements only rewire consumers of later gates, and by (T) they only change columns of higher-numbered gates.
So when the equal-wire candidates `u < g` are compared with `g`, their columns are those of the current circuit.
The heap pops the changed gates in increasing order (a consumer is always numbered above its producer), so each
gate is evaluated once, after all of its changed inputs.

*Rebuild equals the rewired circuit.* A substitution target is a constant or a live wire numbered below the replaced
gate. Such a wire has already been visited and is never replaced later in the same pass. `cf_rebuild` follows every
use of a replaced gate to its target, composing polarities, so it reproduces exactly the rewired circuit of the
pass. It then applies only function-preserving folding and merging.

*Termination.* Every applied replacement removes one gate from the live set. The rebuilt circuit contains only gates
reachable from the outputs. So a pass that applies `k > 0` replacements leaves at most (number of reachable gates
at its start) − `k` reachable gates, and the reachable-gate count strictly decreases from pass to pass. A pass that
applies nothing ends the loop. ∎

**Mechanical cross-checks.**
- The small-case test runs `cf_greedy_pass_reference`, which is written directly from the definitions above with no
  incremental bookkeeping: every trial replacement is judged by re-evaluating the whole rewired circuit from
  scratch. The test asserts that, pass by pass, it makes exactly the same substitutions and produces the same output
  literals as `cf_greedy_pass`. This covers the instantiated address and heaviness circuits at `(6, 3)`, `(7, 3)`
  and `(8, 3)`, and the query pruning at every case of `CF_CASES`.
- At every case of `CF_CASES` it also asserts that `cf_prune_translated` returns exactly the circuit, output
  literals and pass count of `cf_prune`, for both the address and the heaviness circuit.

**At the fixed point** (the last pass applies nothing):
- no live gate has an acceptable replacement among `0`, `1`, `a`, `¬a`, `b`, `¬b`;
- no live gate's column equals that of a lower-numbered live wire or its complement.

So no two distinct live wires have equal or complementary columns, since the higher-numbered one would have been
replaced. Together, these are the replacements that the reviewer's kind-3 standard names (rules §5): a gate
replaceable by `0`, `1`, `a`, `¬a`, `b` or `¬b`, or equal to another non-descendant wire or its negation, on every
valid execution. They are re-certified by independent scans. At the small cases, `cf_find_removable` compares every
gate with every reachable wire and every input wire. At `(13, 5)` and `(15, 7)`, the chunked scan
`cf_chunked_scan` (§I.4.6) does the same.

This procedure is deterministic, and the circuit it returns is the counted circuit. At the listed points at most
two passes are needed (the last applies nothing). The tests print these figures (`address_construction`, or the
`address` record of the large-case test):

| `(m, D)` | template gates (pruned) | gates after instantiation | `A(m, D)` (pruned) | passes | reads `V(m, r)` | address width |
|---|---:|---:|---:|---:|---:|---:|
| `(10, 5)` | 308 | 7,772 | **7,772** | 1 | 56 | 10 |
| `(11, 5)` | 444 | 12,821 | **12,818** | 2 | 67 | 11 |
| `(12, 5)` | 613 | 20,375 | **20,363** | 2 | 79 | 12 |
| `(13, 5)` | 785 | 30,272 | **30,242** | 2 | 92 | 13 |
| `(15, 7)` | 1,141 | 187,968 | **187,727** | 2 | 576 | 15 |

**(e) Count.** `A(m, D)` is the number of gates reachable from the address literals, plus one NOT gate per distinct
negated wire used as an address bit. Such NOT gates feed a read address directly and are allowed by rules §5
kind 3. There are none at the listed points: every address literal there is a positive wire (`cf_not_gates`
returns 0).

**Reads, blocks and stored bits used.**
- `R_j = V(m, r)`.
- Every address lies in `[0, N_H) = [0, ⌈S_j/w⌉)` on every execution (§I.1).
- For `q_j = 1^m`, every read point `1^m ⊕ 1_E` has weight `m − |E| ≥ 2D − r > D`, so it is heavy. Since `α` is
  injective on heavy points, the `V(m, r)` addresses are then pairwise distinct. So the worst case is
  `B_j = V(m, r)`.
- Every bit of every block read is an answer output, so `U_j = w·V(m, r)`.

### I.4.3 Query: `G_Q = Q(m, D)`

The query circuit is built in two steps (`cf_build_query`):

1. **The starter's construction.** It uses the challenge starter's code (`build_query`) and text, reproduced below so
   that the submission is self-contained; only the instance-specific values (the listed `PARAMS`) differ.
2. **Exact pruning of the unranking block.**
   - The block of gates that feeds `v` has the rank `s` as its only input. Its valid inputs are exactly the
     `C(m, D)` ranks `s < C(m, D)`.
   - The block is first copied into literal form: NOT nodes are absorbed into literals, with folding and merging
     re-applied (`cf_rebuild`). It is then pruned by the exact greedy procedure of §I.4.2(d) (`cf_prune`),
     evaluated over every valid rank. That procedure includes the replacement by an equal lower-numbered wire.
   - Finally `q_2[p] = z_p ⊕ v_p` is built, with one XOR per coordinate, or an XNOR when `v_p` is a negated
     literal.

   `Q(m, D)` is the number of gates reachable from `v` and `q_2`, plus one NOT gate per negated `v` literal
   (`cf_Q`). There are none at the listed points.

The pruning matters at `(11, 5)` and `(15, 7)`. At `(11, 5)` the starter's circuit computes `v_9` as
`(s ∧ g) ∨ (¬s ∧ g)` for a wire `g`, a gate equal to the existing wire `g`, and pruning replaces it by `g`. At
`(15, 7)` pruning removes one gate as well. The pruning changes nothing at the other listed points:

| `(m, D)` | starter `build_query` | pruned, `Q(m, D)` (counted) |
|---|---:|---:|
| `(10, 5)` | 256 | **256** |
| `(11, 5)` | 311 | **310** |
| `(12, 5)` | 388 | **388** |
| `(13, 5)` | 458 | **458** |
| `(15, 7)` | 734 | **733** |

The **counted circuit is tested on every valid input at every listed instance** (§I.4.6). Its function is
`v = 1_S` and `q_2 = z ⊕ v`. The test checks it on every rank `s < C(m, D)` and every `z ∈ {0,1}^m`, and the
independent exact scan finds no removable gate and no gate equal to another non-descendant wire or its negation.
At `(13, 5)` and `(15, 7)` the executions are evaluated 32 coin strings at a time
(`cf_query_exhaustive_chunked`, 210,862,080 executions at `(15, 7)`).
The text below describes step 1.

The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, rules §8).

**Irredundancy of the counted query circuit.** This no longer rests on the starter's sampled ODC scans. The
counted circuit is the output of the exact pruning of step 2. By the fixed-point property of §I.4.2(d), at every
`(m, D)`:
- no gate of its unranking block has an acceptable replacement among `0`, `1`, `a`, `¬a`, `b`, `¬b` over the valid
  ranks;
- no two of its wires have equal or complementary columns over the valid ranks.

At the listed instances this is re-certified by the independent scan (§I.4.6, item 6). The starter's own circuit is
*not* irredundant at every point: at `(11, 5)` it contains `(s ∧ g) ∨ (¬s ∧ g)`, which equals `g`. This is why the
counted circuit is the pruned one.

**Gate counts of step 1 (the starter's `build_query`, printed by the tests as `starter_build_query_gates`) at the
listed points:** 256, 311, 388, 458 and 734 at
`(10, 5)`, `(11, 5)`, `(12, 5)`, `(13, 5)` and `(15, 7)`. After the pruning of step 2 the counted values are
`Q = 256`, `310`, `388`, `458` and `733`.

**Exhaustive small-case, invariant, and branch-coverage test (rules §8.5).** `costs.small_case_test()`
exhaustively verifies all **10** cases in `SMALL_CASES` on **every** valid rank `s ∈ [0, C(m, D))` and **every**
mask `z ∈ {0, 1}^m` (2,058,670,336 exhaustive output-wire checks in ~4.5 s via chunked bit-slicing), and
mechanically verifies the simulation invariant (I1)–(I3) (`check_unrank_invariant`) at every step `p = m − 1, …, 0`
and every valid rank `s ∈ [0, C(m, D))` (covering `(6, 3, 3)` within the exhaustive `(6, 3)` sweep, where at `p = 2`
`T = {2: 1, 1: 0, 3: 0}`, no `τ_0` wire exists, and `s_bus = 2 ∈ I_2 = {[0, 3]}`).

**Construction-branch coverage relationship (`SMALL_CASES` vs. listed `PARAMS`):**
- *Rule-level tags:* The 21 firing `_hit(tag)` tags in `build_unrank` and its interval helpers mark every
  **rule-level** construction decision: `block_hull_collapse`, `carry_kb0`, `carry_kb1`, `const_zero`,
  `iv_hull_collapse`, `rule1_skip_t1`, `rule2_trim_rem_w`, `rule3_cap_prefix_skip`, `rule3_only_msb_ge`,
  `rule4_normal_kb0`, `rule4_normal_kb1`, `rule4b_1step_kb0`, `rule4b_1step_kb1`, `rule4b_multistep_kb1`,
  `rule4b_pend_skip`, `rule5_guarded`, `rule5_t1_dom`, `rule5_unguarded`, `rule5b_final_p1`, `rule5b_skip_or_above`,
  and `rule5b_stay1`. (The formatted tag at `costs.py` Rule 4b can also synthesize a 22nd string,
  `rule4b_multistep_kb0`, which never fires in `SMALL_CASES` or the listed `PARAMS`.)
- *Line- and instruction-level backing (covering low-level gate simplification too):* Low-level gate simplification
  and helper internals that are not individually tagged (`lgate` folds, single-argument tables, polarity choices,
  `Circuit.gate` canonicalization/deduplication, output negation, `_check_multistep_r4b` returns, `r4b_msb_only`
  setup) are backed by source-line and bytecode-instruction coverage, measured with `sys.settrace` (with
  `f_trace_opcodes = True`, on CPython 3.12; instruction counts depend on the interpreter version) as the sets of `(co_qualname, f_lineno)` and `(co_qualname, f_lasti)` pairs executed
  inside `costs.py`. These line and instruction figures were measured separately, with a short script that is not
  part of the cost script. The rule-level subset assertion below is part of the cost script.
  - *during `build_unrank`:* **322** lines / **2,494** instructions executed by the 10 exhaustive `SMALL_CASES`
    alone vs. **301** lines / **2,408** instructions executed by the listed
    `PARAMS = [(10, 5), (11, 5), (12, 5), (13, 5), (15, 7)]` (**0** missing lines, **0** missing instructions);
  - *during full `build_query`:* **332** lines / **2,668** instructions by `SMALL_CASES` vs. **311** lines /
    **2,515** instructions by the listed `PARAMS` (**0** missing lines, **0** missing instructions).
- *Executable subset assertion:* `costs.branch_coverage_report(SMALL_CASES, PARAMS)` — invoked and asserted inside
  `costs.small_case_test()` — verifies mechanically that the set of rule-level tags fired by the listed
  `PARAMS` is a subset of the set fired by the 10 exhaustive `SMALL_CASES` alone (`missing == []`).

| Exhaustive `(m, D)` | `C(m, D)` | Masks `2^m` | Output checks | New construction branches covered |
|---|---:|---:|---:|---|
| `(6, 3)` | 20 | 64 | 15,360 | `const_zero`, `carry_kb0/1`, `rule3_only_msb_ge`, Rules 1 & 2, `rule4_normal_kb0/1`, `rule4b_1step_kb0/1`, `rule5_guarded/unguarded/t1_dom`, `rule5b_stay1` & `rule5b_final_p1` |
| `(7, 3)` | 35 | 128 | 62,720 | `rule5b_skip_or_above` (`ι_1` guarded at `p=4`) |
| `(8, 3)` | 56 | 256 | 229,376 | `rule3_cap_prefix_skip` (`M_skip`) |
| `(9, 3), (10, 3), (10, 5), (11, 3), (11, 5)` | 84..462 | 512..2,048 | 36,642,816 | All remaining odd `D` with `6 ≤ m ≤ 11` |
| `(14, 7)` | 3,432 | 16,384 | 1,574,436,864 | `rule4b_multistep_kb1` (`p=7, t=7` & `p=6, t=6`, `j=2`) and `rule4b_pend_skip` |
| `(15, 3)` | 455 | 32,768 | 447,283,200 | `merge_iv_c` interval hull collapse (`len(res) > 8`, at least nine disjoint intervals) and `split_blocks_c` block hull collapse (first and last block indices `k, ke` with `ke − k > 4`, at least six blocks) |

**Per-branch coverage report (`costs.branch_coverage_report()`, asserted inside `small_case_test()`):**

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (the five listed instances) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 0 | `(15,3)`×8 |
| `carry_kb0` | 523 | 493 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22, … (all 10) |
| `carry_kb1` | 536 | 485 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29, … (all 10) |
| `const_zero` | 38 | 27 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3, … (all 10) |
| `iv_hull_collapse` | 1 | 0 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 34 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5, … (all 10) |
| `rule2_trim_rem_w` | 176 | 152 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10, … (all 10) |
| `rule3_cap_prefix_skip` | 18 | 7 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1, … (8 cases) |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 380 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11, … (all 10) |
| `rule4_normal_kb1` | 335 | 336 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16, … (all 10) |
| `rule4b_1step_kb0` | 13 | 10 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_1step_kb1` | 15 | 12 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_multistep_kb1` | 2 | 2 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 4 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 179 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13, … (all 10) |
| `rule5_t1_dom` | 12 | 4 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (6 cases) |
| `rule5_unguarded` | 17 | 7 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (all 10) |
| `rule5b_final_p1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 0 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (9 larger instances
including all six `10^9`/`10^{16}`/`10^{24}` launch points; 205 to 239 deduplicated deterministic `(s, z)` inputs
per case, +143,832 output-wire checks → 2,058,814,168 total in ~8–11 s); **no** rules §8.5 branch coverage is claimed
from `REGIME_CASES`.

### I.4.4 Reconstruction: `G_R`

The client's state holds `v`, `c`, `q_1 = z` (coin wires) and `q_2` (the query circuit's output wires).

- **Subset predicates.** `π_∅ = 1`, and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`,
  `π_E = π_{E \ {max E}} ∧ v_{max E}` is one AND. That is `Σ_{s=2..r} C(m, s)` gates, as in the starter.
- **Heaviness predicates.** For each server `j`, a circuit on the `m` wires of `q_j` outputs
  `h_{j,E} = [|q_j ⊕ 1_E| ≥ D]` for every listed `E` (`cf_build_heavy`):
  1. The template is a thermometer scan over `m` fresh literals `y` (`cf_heavy`): `T_0 = 1`, and
     `T_k ← T_k ∨ (T_{k−1} ∧ y_j)` for `j = m−1, …, 0` and `k = 1, …, D`. Its output is `T_D = [|y| ≥ D]`. It is
     built with functional hashing and pruned exactly over all `2^m` inputs (`cf_template(m, D, "heavy")`).
  2. The template is instantiated for every `E` on the literals of `q_j ⊕ 1_E`, with the functional hashing and
     implicit columns of §I.4.2(c).
  3. The circuit is pruned by the exact greedy procedure of §I.4.2(d), over all `2^m` inputs, with outputs
     `h_{j,E}`.

  The result has `H(m, D)` gates. The circuits for `j = 1` (inputs: the coins) and `j = 2` (inputs: the `q_2`
  wires) are two copies with disjoint input wires, so no gate of one merges with a gate of the other: `2·H(m, D)`.
  At the listed points `H(10, 5) = 1,144`, `H(11, 5) = 1,585`, `H(12, 5) = 2,118`, `H(13, 5) = 2,752` and
  `H(15, 7) = 16,307`. At every listed point the final pruning applies nothing (one pass), and the instantiated
  circuit already has `H(m, D)` gates. The tests print this (`heaviness_construction`, or the `heaviness` record).
- **Masks.** `μ_{j,∅} = h_{j,∅}` is a wire. For `|E| ≥ 1`, `μ_{j,E} = π_E ∧ h_{j,E}` is one AND, so `2·(V(m, r) − 1)`
  gates. Every `h_{j,E}` is non-constant, and the input pairs are distinct.
- **Accumulation.** There are `N = 2·V(m, r)` blocks, `V(m, r)` from each server. AND each of the `w` bits of
  every block with its mask: `w·N` gates. XOR the `N` masked blocks bitwise: `w·(N − 1)` gates. Together that is
  `w·(2N − 1) = w·(4·V(m, r) − 1)`. Compared with the starter, the two `E = ∅` blocks are now masked as well.
- **Selection.** Output bit `c` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
  on the 15 wires of `c`: `3·(w − 1)`.

None of the masking, accumulation or selection gates has a constant input, and all their input pairs differ. So
`G_R = Σ_{s=2..r} C(m, s) + 2·H(m, D) + 2·(V(m, r) − 1) + w·(4·V(m, r) − 1) + 3·(w − 1)` exactly.

### I.4.5 No padding (rules §5)

1. **Kind 1.** Every stored block, that of a heavy `y`, is read by server `j` with `E = ∅` whenever `q_j = y`.
   Every bit of every block read is an answer output.
2. **Kind 2.**
   - **Query bits** are as in the starter.
   - **Answer bits.** The bits of the block for `E` are used by the client whenever `μ_{j,E} = 1`; take an index
     with `E ⊆ S` and a query with `q_j ⊕ 1_E` heavy. Two different answer positions `(E, c) ≠ (E', c')` are
     different functions. For `q_j = 1^m` both read points are heavy and distinct (§I.4.2), and blocks of
     distinct heavy points hold distinct non-zero linear forms of the database (below).
3. **Kind 3.**
   - **Block contents.** The block of a heavy `y` holds, in copy `c`, the linear form
     `⊕_{T ⊆ y, |T| = D} a^c_T`, whose support `{T ⊆ y : |T| = D}` is non-empty. Distinct heavy points have distinct
     supports: if `y ≠ y'` with `y_p = 1` and `y'_p = 0`, then a `D`-subset of `y` containing `p` lies in the first
     support and not the second.
   - **Address circuit.** An independent exact scan runs at every listed point, over all `2^m` queries:
     `cf_find_removable` at `(10, 5)`, `(11, 5)`, `(12, 5)` and five smaller instances, and `cf_chunked_scan` at
     `(13, 5)` and `(15, 7)` (§I.4.6). Both are separate code from the pruning pass: event-driven re-evaluation
     without substitution. They show that every gate's replacement by `0`, `1`, `a`, `¬a`, `b` or `¬b` changes some
     address bit on some query. They also show that no gate's column equals that of another wire or its negation.
   - **From addresses to answers.** A changed address on query `q` makes the read return a different block (a
     replacement that produced an address `≥ N_H` would be inadmissible anyway, rules §3). That block differs from
     the correct one as a function of the database, by the distinct-supports property above.
     So no address gate can be removed without changing an answer output on some valid execution (some database,
     that query), and no address gate equals another wire on every valid execution. The read nodes are not
     removable, because their outputs are answer bits.
   - **Heaviness circuit.** The same independent scan, over all `2^m` values of `q_j`, finds no removable gate and
     no equal wire within the circuit. On valid executions `q_j` takes every value: `q_1 = z` directly, and
     `q_2 = z ⊕ v` for every fixed index.

     One gate replacement may change several outputs `h_{j,E}` at the same value `q_j = y`. Their masked blocks
     could then cancel in the XOR, because two light reads can share a junk block and the linear forms of
     different heavy points can be dependent. So irredundancy is certified at the **output level**, mechanically,
     by `cf_heavy_output_certificate` at every listed instance and every case of `CF_CASES`. For every gate and
     each replacement `0`, `1`, `a`, `¬a`, `b`, `¬b`:
     1. It computes the set `F_y = {E : h_E changes at y}` for each query value `y`.
     2. It finds a `y` and a `D`-set `S` for which the blocks whose masks flip, `{α(y ⊕ 1_E) : E ∈ F_y, E ⊆ S}`,
        have a **non-zero XOR**. Each block is taken as the linear form, over the copy-`c` coefficients, of the
        heavy point stored there.

     The output-change argument is the same for both servers. For server 1 take `z = y`. For server 2 take
     `z = y ⊕ 1_S`, so that `q_2 = y`. With the index of `S` and a database on which that non-zero form is 1 in
     copy `c`, the replacement flips the output bit. In all, 143,436 (gate, replacement) pairs are refuted at the
     five listed instances (6,864, 9,510, 12,708, 16,512 and 97,842).

     The program searches only the sets `S` that contain some `E ∈ F_y`, because a set containing none of them
     flips no mask. Any `S` it reports is checked by the same XOR, so this restriction only speeds the search.
   - **Distinctness across families.** A gate of the `j = 1` heaviness circuit is a function `g(z)` of the coins
     alone, and a gate of the `j = 2` circuit is a function `h(z ⊕ v)`. Suppose `g(z) = h(z ⊕ v)` on all valid
     executions.
     1. Fix `z`. Then `h` is constant on `{z ⊕ 1_S : |S| = D}`.
     2. Since `m ≥ 2D`, every even-weight vector of weight at most `2D` is some `1_S ⊕ 1_{S'}`. So `h` is invariant
        under XOR with every weight-2 vector, and depends only on the parity of its argument.
     3. Then `g` depends only on the parity of `z`.

     The case `g(z) = ¬h(z ⊕ v)` is the same with `¬h` in place of `h`. The test checks that no heaviness wire is a
     parity function of all `m` bits or its negation, so neither can happen.

     The other client gates are as follows:
     - The query-circuit gates depend on the index only (the unranking) or are the outputs `q_2,p = z_p ⊕ v_p`. A
       heaviness gate equal to an index-only wire (or its negation) would be an index-only function of `z`, hence
       constant, which the scan excludes. A `j = 1` gate `g(z)` cannot equal `q_2,p` or its negation, because `q_2,p`
       changes with the index at fixed `z`. A `j = 2` gate `h(q_2)` equal to `q_2,p` or its negation would be an input
       wire of its own circuit or its negation, which the scan excludes.
     - Every output literal of both heaviness circuits is a positive wire at every listed point (asserted by the
       tests). So no NOT gate is needed at a mask input.
   - **Subset predicates.** The gates are `π_E = π_{E∖{c}} ∧ v_c` with `c = max E`, for `2 ≤ |E| ≤ r`. Their
     inputs are `a = π_{E∖{c}}` (the wire `v_{c'}` when `|E| = 2`) and `b = v_c`.
     - *Effect of a replacement.* The predicates that use `π_E`, directly or through other predicates, are the
       `π_{E'}` with `E ⊊ E'`, `|E'| ≤ r`, and `π_{E'} = π_E ∧ ⋀_{x ∈ E' ∖ E} v_x`. So at an index `S`, replacing `π_E`
       changes at most `π_E` and those `π_{E'}` with `E' ∖ E ⊆ S`. Each predicate feeds only masks and further
       predicates. A mask `μ_{j,E'} = π_{E'} ∧ h_{j,E'}` can change only on executions where its read point is
       heavy (`h_{j,E'} = 1`).
     - *Witness execution.* Fix an index `S` on which the replacement changes `π_E`. Take `R` any `|E|`-subset of
       `[m] ∖ S` (possible since `m − D ≥ D > r`), the point `y = 1_{(S ∖ E) ∪ R}` and the coins `z = y ⊕ 1_E`.
       - Server 1 reads, for `E`, the point `z ⊕ 1_E = y`, of weight `(D − |E|) + |E| = D`: heavy.
       - For each `E' ⊋ E` with `E' ∖ E ⊆ S` (the only other predicates that can change), server 1 reads
         `z ⊕ 1_{E'} = y ⊕ 1_{E' ∖ E}`. As `E' ∖ E ⊆ S ∖ E ⊆ y`, this point has weight `D − |E' ∖ E| < D`: light.
       - Server 2 holds `q_2 = z ⊕ 1_S = y ⊕ 1_E ⊕ 1_S = 1_{E ∪ R}`. For each `E' ⊇ E` it reads
         `1_{E ∪ R} ⊕ 1_{E'} = 1_{R ∪ (E' ∖ E)}`, of weight `|E'| ≤ r < D`: light.

       So among the masks that can change, exactly one belongs to a heavy read: server 1's read for `E`, whose mask
       equals `π_E` there and so changes exactly when `π_E` changes at `S`. The client's XOR then gains or loses the block `f(y)`, whose copy-`c` linear form has a
       non-empty support. On a database where that form is 1, the output bit flips.
     - *Indices.* With `[E ⊆ S]` the value of `π_E`, an index `S` (`|S| = D`) on which the replacement changes `π_E`
       exists for each candidate: `S ⊇ E` for `0`, `¬a` and `¬b`; `S ⊉ E` for `1`; `S ⊇ E ∖ {c}`, `c ∉ S` for `a`;
       `c ∈ S`, `S ⊉ E` for `b`. Each is possible since `|E| ≤ r < D ≤ m − D`.
     - *Equal wires.* `π_E` is a non-constant function of the index alone. It is not another `π_{E'}` or its negation:
       with `E ≠ E'` and w.l.o.g. `E ⊄ E'`, an index `S ⊇ E'` that leaves out some element of `E ∖ E'` gives
       `π_{E'} = 1`, `π_E = 0`, and an index `S ⊇ E ∪ E'` gives both 1 (`|E ∪ E'| ≤ 2r < D`). It is not a `v_p`, as
       `|E| ≥ 2`. The unranking wires are not wires of this circuit: they belong to the separately counted query
       circuit (`G_Q`), and the reconstruction circuit receives only the state `v`, `c`, `q_1`, `q_2` as inputs. It is not a heaviness wire
       or its negation: those depend on `z` at a fixed index, or are constant as functions of the index, which the
       scan excludes. It is not a mask (a mask depends on `z` when `E ⊆ S`), nor an accumulation gate (those depend on
       the database).
   - **Masks.** Take `μ_{j,E} = π_E ∧ h_{j,E}` with `|E| ≥ 1`. A mask feeds only the `w` AND gates of its block, so
     replacing it changes only whether that block enters the XOR.
     - Replacing it by `0`, `h_{j,E}` or `¬π_E` changes the output on executions with `E ⊆ S`, the read point heavy
       and its block non-zero in copy `c` (there `μ = 1` and the replacement is 0).
     - Replacing it by `¬h_{j,E}` changes the output on executions where the read point is light: there `μ = 0`, the
       replacement is 1, and the junk block (the block of some heavy point) is non-zero in copy `c` for a suitable
       database.
     - Replacing it by `1` or by `π_E` changes the output on executions with `E ⊆ S` and the read point light, where
       the junk block is non-zero.
     - For distinctness from another mask, `μ_{j,E} ≠ μ_{j',E'}` as functions. If `E ≠ E'`, assume w.l.o.g.
       `E ⊄ E'`, and pick `S ⊇ E'` with `E ⊄ S` (possible since `|S| = D > 2r ≥ |E ∪ E'|`) and a `q_{j'}` making
       `h_{j',E'} = 1`: then `μ_{j',E'} = 1` and `μ_{j,E} = 0`. If `E = E'` and `j ≠ j'`, pick an execution with
       `E ⊆ S` where exactly one of `q_1 ⊕ 1_E` and `q_2 ⊕ 1_E` is heavy.
     - A mask is not the negation of any other wire. It is 0 whenever `E ⊄ S`, and the heaviness and predicate wires
       take both values on those executions.
     - A mask is not equal to a predicate `π_{E'}` (an index-only function, while the mask depends on `z` when
       `E ⊆ S`), nor to a heaviness wire `g(q_j)` (taking `E ⊄ S` would force `g ≡ 0`, but no heaviness wire is
       constant), nor to a query wire (index-only, or `q_2,p`, which varies with `z` when `E ⊄ S`), nor to an
       accumulation gate (those depend on the database).
   - **Accumulation and selection.** These are as in the starter. Each masked bit and XOR changes the output for a
     suitable index, coin string and database, since every block read can be non-zero in copy `c`.
   - **Query circuit.** The pruned circuit is checked by the independent exact scan at every listed instance and at
     every case of `CF_CASES`, over every valid rank with coins `0` and `1^m`. It finds no removable gate and no gate
     equal to another non-descendant wire or its negation (§I.4.3). A refutation on a subset of the valid
     executions is a refutation on all of them.
   - **Preprocessing.** As in §I.4.1: every gate is a distinct non-constant XOR of database bits that is stored
     and read.
4. **Kind 4.** For `q_j = 1^m` the `V(m, r)` addresses are pairwise distinct (§I.4.2). So no read addresses the
   same block as another read on every execution. Reads of light points may coincide with other reads on some
   executions, which rules §5 allows.
5. **Kind 5.** Both errors are zero.

### I.4.6 Cost script and tests for Part I

The cost script has three modes: `small_case_test`, `large_case_test_cfd` and `size`. Measured locally, they take
about 45 s, 60 s and 36 s, with peak memory 226 MB, 360 MB and 352 MB.

**`small_case_test`** runs the starter's query-circuit test and branch-coverage report (§I.4.3), the split-download
test (§II.4.4), and `cf_small_case_test`. The last runs these checks for every `(m, D)` in
`CF_CASES = (6,3), (7,3), (8,3), (9,3), (10,3), (10,5), (11,5), (12,5)`. These include the listed instances
`(10, 5)`, `(11, 5)` and `(12, 5)`. On all `2^m` queries:
1. **Addresses.** The built address circuit gives `α(q ⊕ 1_E)` for every read `E`, compared with the direct
   definition (`rank`), and every address is `< N_H`.
2. **Heaviness.** The built heaviness circuit gives `[|q ⊕ 1_E| ≥ D]` for every `E`.
3. **Irredundancy.** `cf_find_removable` finds no removable gate in either circuit.
4. **No parity wires.** No heaviness wire is the parity of all `m` bits or its negation.
5. **Counts.** `cf_GA` and `cf_H` equal the reachable gate counts of the built circuits.
6. **Query circuit (rules §8.5).** The counted query circuit (`cf_build_query`) is evaluated on every valid rank
   `s < C(m, D)` and every coin string `z ∈ {0,1}^m`: 258,048, 946,176 and 3,244,032 executions at the three listed
   instances, against the direct colex enumeration (`v = 1_S`, `q_2 = z ⊕ v`). The independent scan over every
   rank, with coins `0` and `1^m`, finds 0 removable gates (`cf_query_exhaustive`).
7. **Heaviness at the output level.** `cf_heavy_output_certificate` refutes every (gate, replacement) pair as
   described in §I.4.5: 6,864, 9,510 and 12,708 pairs at the three listed instances.
8. **Pruning against its reference.** Before the checks above, the test runs `cf_prune`'s loop with both
   `cf_greedy_pass` and the from-scratch `cf_greedy_pass_reference` of §I.4.2(d) at every pass. It asserts
   identical substitutions and output literals:
   - for the instantiated address and heaviness circuits at `(6, 3)`, `(7, 3)` and `(8, 3)`;
   - for the query circuit's unranking block at every case of `CF_CASES`.
9. **Implicit columns against explicit columns.** At every case of `CF_CASES`, for both circuits:
   - `cf_instantiate_translated` builds exactly the node list, inputs and output literals of
     `_cf_instantiate_explicit`;
   - `cf_prune_translated` returns exactly the circuit, output literals and pass count of `cf_prune`;
   - on the unpruned instantiated circuit, the chunked scan (chunks of `2^{m−2}` queries) reports only gates that
     `cf_find_removable` also reports, and it reports something iff `cf_find_removable` does. The unpruned address
     circuits at `(7, 3)`, `(11, 5)` and `(12, 5)` contain 1, 3 and 12 removable gates, and the chunked scan finds
     exactly those.

It then **simulates the whole protocol** with 16 random copies, using the built address and heaviness circuits:
- storage at the rank addresses, reads at `α(q_j ⊕ 1_E)`, masks `π_E ∧ h_{j,E}`, output bit `c`;
- every rank `s`, and every mask `z` for `(6, 3)`, `(7, 3)` and `(8, 3)`, or 24 / 16 / 8 pseudo-random masks per
  rank at `(10, 5)`, `(11, 5)` and `(12, 5)`;
- 39,872 executions in total, all with output `x_i`;
- 205,101 non-zero blocks of light points were correctly masked out, so the masking is exercised.

**`large_case_test_cfd`** (`cf_large_case_test`) tests the listed instances `(13, 5)` and `(15, 7)` exhaustively,
with chunked evaluation so that memory stays small. It builds the counted circuits with the same functions as the
`size` mode (`cf_build_answer`, `cf_build_heavy`, `cf_build_query`).
1. **Addresses, on every query.** The address circuit is evaluated on all `2^m` queries, `2^12` at a time
   (`cf_chunked_outputs`, plain `_cf_eval_all` on each chunk). The full column of every address bit is assembled
   and compared with the direct rank column, translated by `1_E`. This covers all 92 reads × 8,192 queries at
   `(13, 5)` and all 576 reads × 32,768 queries at `(15, 7)`.
2. **Heaviness, on every query**, likewise against the direct column of `[|y| ≥ D]`.
3. **Independent chunked kind-3 scan** (`cf_chunked_scan`) on both circuits.
   - For every reachable gate and each replacement `0`, `1`, `a`, `¬a`, `b`, `¬b`, chunk by chunk, it propagates
     the complement of the gate and marks the replacement refuted once it changes some output literal on some query
     of the chunk. A refutation on one chunk is a refutation.
   - For equal wires, every reachable wire and input wire gets a chain of BLAKE2b digests of its chunk columns,
     normalised so that the wire is 0 on query 0 (complemented otherwise). Two wires that are equal or
     complementary on all queries have equal chains. So pairwise distinct chains prove that no wire equals another
     wire or its negation.
   - Result: no unrefuted pair and no two equal chains, in either circuit, at both instances.
4. **No parity wires** in the heaviness circuit.
5. **Counts.** `cf_GA` and `cf_H` equal the reachable gate counts: 30,242 and 2,752 at `(13, 5)`, 187,727 and
   16,307 at `(15, 7)`. Every address and heaviness output literal is a positive wire. The construction figures of
   §I.4.2(d) and §I.4.4 and the starter's query count are printed as well.
6. **Query circuit, on every valid input** (`cf_query_exhaustive_chunked`): every rank and every coin string,
   10,543,104 and 210,862,080 executions, plus the same independent scan as item 6 above.
7. **Heaviness at the output level.** `cf_heavy_output_certificate`: 16,512 and 97,842 pairs refuted.
8. **Protocol.** It simulates 48 ranks spread over `[0, C(m, D))` (including the first and last) with 2
   pseudo-random masks each and 16 random copies: 96 executions per instance, all with output `x_i`. 356 and 4,470
   non-zero junk blocks were masked out.

Because every listed instance is tested on every input, either by `cf_small_case_test` or by
`cf_large_case_test`, every branch of the address and heaviness construction and of the pruning code that the
listed circuits use is exercised (rules §8.5). The implicit-column code is the code that builds the listed
circuits at every `(m, D)`, small cases included, and item 9 ties it to the explicit-column reference.

## I.5. The cost theorem

Collecting §I.4, each server has:
- `S_j = w·N_H`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`;
- `G_A,j = A(m, D)`, `G_P,j = w·Z(m, D)`;
- `C_q,j = m` and `C_a,j = w·V(m, r)`.

The client has `G_Q = Q(m, D)` and `G_R` as in §I.4.4. Both servers are identical, so each maximum in the scored
costs is that server's value:

    W = w·V(m, r) + A(m, D),   S = w·N_H,   C = m + w·V(m, r),   L = Q(m, D) + G_R,   P = w·N_H + w·Z(m, D),

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`cf_point(m, D)`).

## I.6. Native points of Part I

`costs.py` declares five instances (`CF_PARAMS`), with ids `cm10D5`, `cm11D5`, `cm12D5`, `cm13D5` and `cm15D7`. All
have odd `D` with `2D ≤ m`: `r = 2` for `D = 5` and `r = 3` for `D = 7`.

| Quantity (per server, both identical) | `(10, 5)` | `(11, 5)` | `(12, 5)` | `(13, 5)` | `(15, 7)` |
|---|---:|---:|---:|---:|---:|
| `C(m, D)` | 252 | 462 | 792 | 1,287 | 6,435 |
| `n0 = w·C(m, D)` | 8,257,536 | 15,138,816 | 25,952,256 | 42,172,416 | 210,862,080 |
| `N_H` (light points dropped) | 638 (386) | 1,486 (562) | 3,302 (794) | 7,099 (1,093) | 22,819 (9,949) |
| `S_j = w·N_H` | 20,905,984 | 48,693,248 | 108,199,936 | 232,620,032 | 747,732,992 |
| `R_j = B_j = V(m, r)` | 56 | 67 | 79 | 92 | 576 |
| `U_j = w·V(m, r)` | 1,835,008 | 2,195,456 | 2,588,672 | 3,014,656 | 18,874,368 |
| `G_A,j = A(m, D)` | 7,772 | 12,818 | 20,363 | 30,242 | 187,727 |
| `Z(m, D)` | 1,930 | 5,120 | 12,550 | 29,060 | 114,688 |
| `G_P,j = w·Z(m, D)` | 63,242,240 | 167,772,160 | 411,238,400 | 952,238,080 | 3,758,096,384 |
| `C_q,j`, `C_a,j` | 10, 1,835,008 | 11, 2,195,456 | 12, 2,588,672 | 13, 3,014,656 | 15, 18,874,368 |
| `G_Q = Q(m, D)` (pruned) | 256 | 310 | 388 | 458 | 733 |
| `H(m, D)` | 1,144 | 1,585 | 2,118 | 2,752 | 16,307 |
| `G_R` | 7,408,008 | 8,850,714 | 10,424,679 | 12,129,921 | 75,597,329 |

For example, `G_R` at `(10, 5)` is
`C(10, 2) + 2·1,144 + 2·55 + 32768·223 + 3·32767 = 45 + 2,288 + 110 + 7,307,264 + 98,301 = 7,408,008`.
At `(15, 7)`, with `r = 3`, it is
`C(15, 2) + C(15, 3) + 2·16,307 + 2·575 + 32768·2,303 + 3·32767 = 105 + 455 + 32,614 + 1,150 + 75,464,704 + 98,301
= 75,597,329`.

Compared with the uncompacted starter instance (`S_j = w·2^m`), storage falls by 37.7%, 27.4%, 19.4%, 13.3% and
30.4%. Server work rises by `A(m, D) − m`, which is 0.42%, 0.58%, 0.79%, 0.99% and 0.98% of `W`. The degree-7
instance keeps a large light fraction (`V(15, 6)/2^15 = 30.4%`) at a much larger `n0` than any `D = 5` instance
with comparable compaction. That is why it wins at `4n`.

---

# Part II — Split full download

Notation. `w = 32768`. For a database `x ∈ {0,1}^{n0}`, bit positions are `0, …, n0 − 1`. `⌈·⌉`, `⌊·⌋` are
ceiling and floor. `ℓ = max(1, ⌈log₂ n0⌉)` is the number of index wires (rules §3). A "literal" is a wire or its
negation. All gates are two-input Boolean functions (cost 1); wires, fan-out and constants are free (rules §3).

## II.0. The theorem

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
§II.4.3; e.g. `Dec(2) = 4`, `Dec(3) = 12`, `Dec(4) = 24`, `Dec(7) = 164`, `Dec(8) = 304`, `Dec(15) = 33,236`).
Server 1 is the larger server in every maximum, so the scored costs are

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1.

## II.1. The scheme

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
selector circuit of §II.4.3.

## II.2. Correctness

For every database `x` and every index `i < n0`, `a_1 ‖ a_2 = x` (by the layout), and the selector outputs
`y_i` on every valid index (Lemma 3 in §II.4.3). The scheme uses no coins, so the output is `x_i` with probability 1:
`ε_c = 0`, declared `kc = "perfect"`.

## II.3. Privacy

Server `j`'s view is `DS_j`, its (empty) coins, the query, the blocks read and the answer. The query is the empty
string for every index, and the blocks read and the answer are fixed functions of `DS_j` (constant addresses).
So for every database and every two indices `i, i'`, the view has exactly the same distribution (it is a fixed
value): statistical distance 0, `ε_p = 0`, declared `kp = "perfect"`.

## II.4. Circuits and exact counts

### II.4.1 Preprocessing and storage

`DS_j` is a copy of `h_j` database bits (wiring). `S_j = h_j`, `G_P,j = 0`. Every stored bit is forwarded to the
answer (an output) on every execution, so `U_j = S_j` and no stored bit is padding (kind 1).

### II.4.2 Answer

`R_j = ⌈h_j/w⌉` read nodes at the distinct constant addresses `0, …, ⌈h_j/w⌉ − 1`, so `B_j = R_j` on every
execution. Every address is in `[0, ⌈S_j/w⌉)`. No gates: `G_A,j = 0`. Every read node has at least one output wire
below `S_j` (block `t` contains position `t·w < h_j`), and every such wire is an answer output, so no read can be
removed (removing one would replace answer bits that vary with the database by constants or other wires).
`W_j = w·R_j`.

### II.4.3 Reconstruction: `G_R`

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

Summing (a)–(c) gives `G_R` of §II.0. The circuit contains no NOT gate and every gate feeds the output.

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

*No gate equals another existing wire.* The reviewer standard of rules §5 kind 3 also asks whether a gate's output equals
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
§II.4.4 confirms all of this exhaustively on small parameters.

### II.4.4 Cost script and small-case test

`costs.py` builds the reconstruction circuit gate by gate (`sd_build_select`, with a builder that folds constants and
merges identical gates exactly like `checkers/reference_circuits.py`). `sd_small_case_test()`:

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
4. **Closed-form count check** on 2,521 parameter pairs (`λ = 2, …, 8`, many `n0` for each, two `λ = 15`
   instances including `n0 ≡ 18944 (mod 2^15)` and one `λ = 14` instance with `n0 ≡ 2560 (mod 2^14)`, as at the
   listed points): built gate count `= G_R(n0, λ)`.

The rest of the theorem (`S_j`, `R_j`, `B_j`, `U_j`, `G_A,j`, `G_P,j`, `C_q,j`, `C_a,j`, `G_Q`) consists of the
closed forms of §II.0, which `costs.sd_point()` evaluates literally. The circuits at the listed points (`n0` up to
`7.6·10^8`) have up to about `1.5·10^9` gates and are not built; their counts are the closed form proved in §II.4.3
and checked against the builder above, including at `λ = 15` with the last-row length `ρ = 18,944` and at `λ = 14`
with `ρ = 2,560`, exactly as at the listed points.

## II.5. The cost theorem

Collecting §II.4: `S_j = h_j`, `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`, `G_A,j = G_P,j = 0`, `C_q,j = 0`, `C_a,j = h_j`,
`G_Q = 0`, `G_R` as in §II.0, perfect correctness and privacy. Since `h1 ≥ h2`, every maximum is attained by server 1:

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1.


## II.6. Native points of Part II

Two split-download instances (`SD_PARAMS`), used as the `Y` parts of Part III. `λ` minimises `G_R` at each `n0`
(checked against `λ ± 1`). All side conditions hold (`λ ≥ 2`, `n0 > 2^λ`, `ρ ≥ 2`); `n0` is even, so
`h1 = h2 = n0/2`.

| id | `n0` | `λ` | `R = ⌈n0/2^λ⌉` | `ρ` | `h_j = S_j = U_j = C_a,j` | `R_j = B_j` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sd_n760531456_l15` | 760,531,456 | 15 | 23,210 | 18,944 | 380,265,728 | 11,605 | 1,521,142,565 |
| `sd_n265079296_l14` | 265,079,296 | 14 | 16,180 | 2,560 | 132,539,648 | 4,045 | 530,207,661 |

For example `G_R(760,531,456, 15) = Dec(15) + 23,209·65,535 + (2·18,944 − 1) + 3·23,209
= 33,236 + 1,521,001,815 + 37,887 + 69,627 = 1,521,142,565`. `G_A = G_P = C_q = G_Q = 0`.

---

# Part III — Nominated direct sums at n = 10^9

## III.1 The nominations

`costs.nominations()` returns four automatic direct sums `(X, a, Y, b)` (rules §5.3), all at `n = 10^9`:

| # | `(X, a, Y, b)` | `a·n_X + b·n_Y` | budget |
|---|---|---|---|
| 1 | `(cm15D7, 4, cm13D5, 4)` (headline) | 843,448,320 + 168,689,664 = 1,012,137,984 | `S ≤ 4n` |
| 2 | `(cm11D5, 13, cm12D5, 31)` | 196,804,608 + 804,519,936 = 1,001,324,544 | `S ≤ 4n` |
| 3 | `(cm10D5, 89, sd_n265079296_l14, 1)` | 734,920,704 + 265,079,296 = 10^9 | `S ≤ 2n` |
| 4 | `(cm10D5, 29, sd_n760531456_l15, 1)` | 239,468,544 + 760,531,456 = 10^9 | `S ≤ n` |

Coverage `a·n_X + b·n_Y ≥ n` holds in every row (with equality in rows 3 and 4).

**Correctness and privacy.** Both parts of every sum are perfectly correct and perfectly private (§I.2–§I.3 and
§II.2–§II.3).
- So the correctness error of each sum is 0, and its privacy error is `0 + 0 = 0 ≤ 2^{-128}`, which is the validity
  condition of rules §5.3.
- The client queries the parts with independent coins. The part that does not hold `i` receives a valid dummy query
  (rules §5.3).

**Costs.** All costs follow from the rules §5.3 table and the per-server values of §I.6 and §II.6.
- Both servers are identical in every part, since the split-download `n_Y` are even.
- Every compacted `S_X = w·N_H` is a multiple of `w`, so `S̄_X = S_X`.
- In rows 1 and 2, `Y` is also compacted (each copy aligned).

| # | `S` | `R = a·R_X + b·R_Y` | `G_A = a·A_X + b·A_Y` | `W = w·R + G_A` | `C` | `P = S + a·G_P,X + b·G_P,Y` |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 4·747,732,992 + 4·232,620,032 = 3,921,412,096 | 4·576 + 4·92 = 2,672 | 4·187,727 + 4·30,242 = 871,876 | 88,427,972 | 87,556,124 | 22,762,749,952 |
| 2 | 13·48,693,248 + 31·108,199,936 = 3,987,210,240 | 13·67 + 31·79 = 3,320 | 13·12,818 + 31·20,363 = 797,887 | 109,587,647 | 108,789,783 | 18,916,638,720 |
| 3 | 89·20,905,984 + 132,539,648 = 1,993,172,224 | 89·56 + 4,045 = 9,029 | 89·7,772 = 691,708 | 296,553,980 | 295,855,370 | 7,621,731,584 |
| 4 | 29·20,905,984 + 380,265,728 = 986,539,264 | 29·56 + 11,605 = 13,229 | 29·7,772 = 225,388 | 433,713,260 | 433,480,970 | 2,820,564,224 |

Here `C = C_q,X + C_q,Y + a·C_a,X + b·C_a,Y`. For row 1 that is `15 + 13 + 4·18,874,368 + 4·3,014,656`.
`W = 32768·2,672 + 871,876 = 87,556,096 + 871,876`.
`P = 3,921,412,096 + 4·3,758,096,384 + 4·952,238,080`.

**Client cost.** `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3`, where:
- `D` and `E` are the reference circuits of `checkers/reference_circuits.py`;
- `Sel(P, k) = min(G_R,P + 3(k−1)(C_a,1 + C_a,2), k·G_R,P + 3(k−1))` for `k ≥ 2`, and `Sel(P, 1) = G_R,P`.

| # | `G_Q,X + G_Q,Y` | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` | `Sel(Y, b)` | `L` |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 733 + 458 | 111 | 25 | 155 | min(415,335,953, 302,389,325) | min(66,393,729, 48,519,693) | 350,910,503 |
| 2 | 310 + 388 | 157 | 27 | 117 | min(166,923,546, 115,059,318) | min(476,385,639, 323,165,139) | 438,225,459 |
| 3 | 256 + 0 | 130 | 25 | 161 | min(976,292,232, 659,312,976) | 530,207,661 | 1,189,521,212 |
| 4 | 256 + 0 | 130 | 25 | 60 | min(315,689,352, 214,832,316) | 1,521,142,565 | 1,735,975,355 |

The protected `depir_point` checker reproduces all twenty numbers from the native points. The declared check entry
is the headline (row 1), and the checker also passes on rows 2 to 4. The storage limits of rules §4.3 hold:
`5·10^8 ≤ S ≤ 10^14`.

## III.2 What the sums achieve

The headline is a storage-budget record `W within S ≤ 4n`. The best value within `4n` known to me is
`W = 109,588,477`, the sum `(cm11D5, 13, cm12D5, 31)` of submission 510298a1 (the `D = 5` version of this
construction, by the same solver).

| budget | this submission (row 1) | previous best | ratio |
|---|---:|---:|---:|
| `S ≤ 4n` | 88,427,972 | 109,588,477 | 0.807 |

That is more than 10% below (rules §6.1 clause 3). `C` and `L` also fall, by the ratios 0.805 (87,556,124 vs
108,789,783) and 0.801 (350,910,503 vs 438,225,459). `P` rises (22,762,749,952 vs 18,916,638,720).

Rows 2 to 4 are the nominations of 510298a1, re-costed with the new address circuits (`W` lower by 830, 801 and
261 gates). They are listed for completeness and are not claimed as records.

**How the nominations were chosen.** I searched exhaustively over:
- the compacted instances `(m, D)` with `D = 3, m = 6…25`, `D = 5, m = 10…25`, `D = 7, m = 14…25` and
  `D = 9, m = 18…25` (estimated costs, exact `A` only where built);
- every copy count `a`, and pairs of instances;
- the remainder filled by either a split download or copies of another instance.

The best `W` within `4n` with every part at `m ≤ 15` is row 1. Sums using `(16, 7)` (697 reads at `m = 16`) were
not built: their address circuits do not fit the 120 s / 512 MB test budget with this code. No claim is made about
them. `D = 7` beats `D = 5` at `4n` because `(15, 7)` stores only 69.6% of
`{0,1}^15`, while a `D = 5` instance large enough to need few copies stores almost all of its points.

---

# Relation to published work (all parts)

- **Part I.**
  - The underlying scheme is the finite-difference (Reed–Muller-style) two-server PIR of Henzinger and Ragavan,
    *Two-Server Private Information Retrieval in Sublinear Time and Quasilinear Space* (2022), with 4 KiB
    records and bit-sliced copies as in the challenge's starter. Its correctness is the mixed-difference identity
    of Lemma 1.
  - **What is new here** is the compacted storage:
    - only the `N_H` heavy evaluation points are stored, at their rank `α(y)`;
    - each read address is computed by an exactly pruned rank circuit, with functional hashing and a greedy
      single-gate pruning to a fixed point;
    - the client masks out the blocks of light read points with heaviness predicates.

    The zero evaluations are not stored, and the client knows from its own query when a read is one of them.
    At the five listed instances this removes 37.7%, 27.4%, 19.4%, 13.3% and 30.4% of storage, at under 1% more
    server work (§I.6).
  - New relative to 510298a1: the degree-7 instance `(15, 7)` and `(13, 5)`, and the template-then-instantiate
    construction with implicit (translated) columns that makes exact pruning and exhaustive testing feasible at
    `m = 15`.
- **Part II.** The trivial download scheme (Chor, Goldreich, Kushilevitz and Sudan, FOCS 1995 / J. ACM 1998), split
  across two servers so that each stores half of the database. The client uses a selector in the style of Klein
  and Paterson (IEEE Trans. Computers, 1980). Only its exact count `G_R(n0, λ)` is claimed, at every `λ` in range.
- **Part III** uses only the challenge's automatic direct-sum conversion (rules §5.3).

No asymptotic claims are made. All counts are exact.
