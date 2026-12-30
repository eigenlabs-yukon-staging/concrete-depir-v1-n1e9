# The group-triple cubic scheme at (g, k) = (30, 6) with precomputed subset sums and a shared zero block (computed read addresses): 3 points with L = 12,055 and C = 3,840

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the 3 native points (§6).
> No prior results are relied on. The client is the one of the group-triple scheme at `(g, k) = (30, 6)` (submission
> 9d5792aa), and the server layout is that of the precomputed group-triple scheme at `(30, 6)` (submission 0c5de75a),
> both by the same solver; their
> construction and analysis are restated in full here (§1, §4).

**Notation.**
- `w = 32768`. Bits are XOR-ed over F₂, and `e_p` is the unit vector at position `p`.
- `C(a, b)` is a binomial coefficient.
- A **literal** is a wire or its negation, written `(u, 1)` / `(u, 0)`.
- A gate is any two-input Boolean function, at cost 1. Wires, fan-out and constants are free (rules §3).
- A chain or tree of `t` terms uses `t − 1` two-input gates.

## 0. The theorem

**Parameters.** Integers `g ≥ 3`, `k ≥ 1` and `G` with `1 ≤ G ≤ 2^k`, and `C(g − 1, 2)·4^k ≥ w`. Put:
- `K = 2^k`, `T = C(g, 3)`, `m = g·K` (the number of variables) and `n0 = T·K^3` (the database size);
- the **coordinate blocks**: the `K` offsets `0..K−1` of a variable group are split into `G` consecutive blocks
  `B_0, …, B_{G−1}`. The first `K mod G` blocks have `⌈K/G⌉` offsets and the others `⌊K/G⌋`. Block `h` has
  `s_h` offsets, starting at `o_h`;
- `Σ = Σ_h (2^{s_h} − 1)` and `Π = Σ_h (2^{s_h} − s_h − 1)`;
- for `2 ≤ W' ≤ g − 1`, `L1(W') = C(W', 2)·K^2` and `m1(W') = ⌈L1(W')/w⌉`;
- for `0 ≤ U ≤ g − 3`, `L2(U) = C(g − 1 − U, 2)·K^2` and `m2(U) = ⌈L2(U)/w⌉`;
- `M = Σ_{W'} m1(W') + Σ_U m2(U)`;
- the range condition says `L1(g − 1) ≥ w`, so the last record of structure 1 has at least one full part;
- **run starts.** The record runs of §1 (one per record family `(·, h)` and part `κ`, of `2^{s_h} − 1` blocks) are
  numbered from block 1. Each run starts at block `s = 1 + Σ (2^{s_{h'}} − 1)`, the sum taken over the earlier
  runs, in the order of §1;
- **address constants of a run** with `s_h ≥ 2` starting at `s`: write `s − 1 = 2^{s_h}·α_s + β_s` with
  `0 ≤ β_s < 2^{s_h}`, put `h0 = α_s + [β_s > 0]`, `λ = bitlength(h0)`, `η = 2^λ + h0` and
  `v = 2^{s_h}·η − (s − 1)`. Then `v = 2^{s_h + λ} + v_lo`, with `v_lo = (2^{s_h} − β_s) mod 2^{s_h}`;
- **address groups.** For each variable group `V < g` and block `h`, the address group `(V, h)` is the set of runs
  of structure 1 with `W' = V` (if `V ≥ 2`) and of structure 2 with `U = V` (if `V ≤ g − 3`). All their reads are
  addressed by the same query wires `z'_{V, o_h}, …, z'_{V, o_h + s_h − 1}`. Its address gates number
  `A_{V,h} = 0` if `s_h = 1`, and otherwise `|J| + (s_h − 1)·[J ≠ ∅ or some run of the group starts at s ≥ 2]`. Here
  `J` is the set of `j < s_h` with `bit_j(v_lo) = 1` for some run of the group. `A = Σ_{V,h} A_{V,h}`. This is a
  procedure-defined count, evaluated by `costs.gp_addr_total` (`group_addr_count`) and compared with the built
  circuits (§4.6).

**Theorem.** For all such `(g, k, G)` there is a two-server PIR scheme for `n0`-bit databases with **perfect
correctness** and **perfect privacy**. Both servers are identical, and each has exactly:

| Quantity (each server) | Value |
|---|---|
| `S_j` | `w·(1 + Σ·M) − (w·m1(g−1) − L1(g−1))` |
| `R_j` = `B_j` | `G·M` (`B_j` as the worst case, attained when every block of query bits is non-zero) |
| `U_j` | `2·G·T·K^2` (worst case, attained in the same executions) |
| `G_A,j` | `T·K^2·(2G + 4) − m + A` |
| `G_P,j` | `2·Π·T·K^2` |
| `C_q,j` = `C_a,j` | `m` |

The client has:
- `G_Q = Q(g, k)`, the number of gates of the query circuit of §4.3 that feed an output. This is a
  procedure-defined count (rules §3, §8), computed by `costs.GQ`.
- `G_R = 3m − 1`.

The scored costs are `W = w·G·M + G_A,j`, `S = S_j`, `C = 2m`, `L = Q(g, k) + 3m − 1` and `P = S_j + G_P,j`.

**Listed instances.** `(g, k) = (30, 6)` with `G = 64, 32, 22` (§6).

## 1. The scheme

**Index, polynomial, query and reconstruction** are those of the group-triple scheme.

**Index layout.**
- The index `i < n0` arrives as `ℓ = ⌈log₂ n0⌉` wires.
- Write `i = t·K^3 + c·K^2 + b·K + a` with `a, b, c < K` and `t < T`. Then `a`, `b` and `c` are the low `3k`
  wires (pure wiring), and `t` is the remaining `ℓ − 3k = ⌈log₂ T⌉` wires.
- `t` is the colex rank of a 3-subset `{u < v < w}` of `[g]`: `t = u + C(v, 2) + C(w, 3)`. This is a bijection
  between `[T]` and the 3-subsets.
- The `m` variables are `z_{j,o}` for a group `j < g` and an offset `o < K`, at position `p = j·K + o`.
- The index's **variable set** is `S_i = {(u, a), (v, b), (w, c)}`: three variables in three distinct groups.
- The map `i ↦ S_i` is injective. The three groups determine `t`, and the offset in the smallest, middle and
  largest group determines `a`, `b` and `c` respectively.
- Write `x_t[c, b, a] = x_{t·K^3 + c·K^2 + b·K + a}`.

**Polynomial.** `f(z) = ⊕_{i < n0} x_i · Π_{q ∈ S_i} z_q`, homogeneous multilinear of degree 3 in `m` variables.

**Query.**
- The client draws `z` uniformly from `{0,1}^m` (`m` coins).
- It computes `v = 1_{S_i}` (weight 3).
- It sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2, and keeps `v` as its state.

**Answer.** Server `j` receives `z'` and returns, for every `p < m`, the bit

    A[p] = f(z') ⊕ f(z' ⊕ e_p) = ⊕_{i : p ∈ S_i} x_i · Π_{q ∈ S_i \ {p}} z'_q .

**Reconstruction.** With answers `A¹` and `A²`, the client outputs `⊕_p v_p ∧ (A¹[p] ⊕ A²[p])`.

**What is new: the stored structure and how the answer is computed.**

- **Record families.** The triples are grouped two ways:
  - by their largest group: the triples `(u, v, W')` with `u < v < W'`, in colex order. There are `C(W', 2)` of
    them, and the `j`-th has local index `j`;
  - by their smallest group: the triples `(U, v, w)` with `U < v < w`, in colex order. There are
    `C(g − 1 − U, 2)` of them.
- **Subset-sum records.** For a coordinate block `h` and a subset `T'` of `B_h`, written as an `s_h`-bit integer
  whose bit `j` refers to offset `o_h + j`:

      Y1_{W',h,T'}[j·K^2 + b·K + a] = ⊕_{c ∈ T'} x_{t_j}[c, b, a]    (length L1(W'), t_j the j-th triple with largest group W'),
      Y2_{U,h,T'}[j·K^2 + c·K + b]  = ⊕_{a ∈ T'} x_{t_j}[c, b, a]    (length L2(U),  t_j the j-th triple with smallest group U).

- **Storage (both servers).** Block 0 is the **zero block** `0^w`. The record runs follow from block 1.
  - Structure 2 comes first: for `U = 0, …, g − 3`, then `h = 0, …, G − 1`, then `κ < m2(U)`, a run of
    `2^{s_h} − 1` blocks starting at block `s2(U, h, κ)`. Block `s2(U, h, κ) + T' − 1` (`1 ≤ T' < 2^{s_h}`) holds
    part `κ`, meaning bits `[κw, (κ+1)w)`, of record `Y2_{U,h,T'}`.
  - Structure 1 follows, for `W' = 2, …, g − 1`, with runs `s1(W', h, κ)` defined in the same way.
  - The runs are consecutive. These are the run starts `s` of §0.
  - **No empty-subset records are stored.** The zero block replaces every `Y_{·,h,0} = 0`, and a read is
    redirected to it when its block of query bits is 0.
  - In the last block of a record part, positions at or beyond the record length are alignment gaps holding
    constant 0.
  - The stored length ends at the last record bit, which is part `m1(g − 1) − 1` of record
    `Y1_{g−1, G−1, 2^{s_{G−1}}−1}`. That gives the formula for `S_j`. Positions of the final block at or beyond
    `S_j` are not stored and read as constant zeros (rules §3).
  - So every stored gap is followed by a further record part, which starts at the next block boundary.

**Answer computation.**
1. **Reads.** For every `W'`, `h` and `κ < m1(W')`, with `T' = z'_{W'}|_{B_h}` (the `s_h` query wires
   `z'_{W', o_h}, …, z'_{W', o_h + s_h − 1}`, least significant first), read the block at address
   `addr(s, T') = 0` if `T' = 0` and `s + T' − 1` otherwise, where `s = s1(W', h, κ)`. This returns part `κ` of
   `Y1_{W',h,T'}`, or the zero block, which is part `κ` of `Y1_{W',h,0}`. Likewise, for every `U`, `h` and
   `κ < m2(U)`, read with `T'` the block-`h` query wires of group `U` and `s = s2(U, h, κ)`. The address is a
   constant base plus an offset computed by the address subcircuit of §4.2.
2. **Folds.** For each triple `t = (u, v, w)`, with local indices `j1` (among the triples with largest group `w`)
   and `j2` (among those with smallest group `u`):
   - `Q_t[b][a] = ⊕_h read1(w, h)[j1·K^2 + b·K + a]`;
   - `Z_t[c][b] = ⊕_h read2(u, h)[j2·K^2 + c·K + b]`.

   Each is an XOR chain over `h`, where `read(·)[p]` denotes bit `p mod w` of part `⌊p/w⌋`.
3. **Terms.**
   - `z'_{v,b} ∧ Q_t[b][a]` goes to `A[(u, a)]`;
   - `z'_{u,a} ∧ Q_t[b][a]` goes to `A[(v, b)]`;
   - `z'_{v,b} ∧ Z_t[c][b]` goes to `A[(w, c)]`.

   Each output `A[p]` is one XOR chain over all its terms, from all triples in colex order.

## 2. Correctness

**Lemma 1.** On every execution, `Q_t[b][a] = ⊕_c z'_{w,c} x_t[c, b, a]` and `Z_t[c][b] = ⊕_a z'_{u,a} x_t[c, b, a]`.

*Proof.* The read of `(w, h, κ)` returns part `κ` of `Y1_{w,h,T'}` with `T' = z'_w|_{B_h}` (the zero block when
`T' = 0`). Its bit at
`p = j1·K^2 + b·K + a` is `⊕_{c ∈ B_h} z'_{w,c} x_t[c, b, a]`. The blocks `B_h` partition `[K]`, so the XOR over
`h` is `⊕_c z'_{w,c} x_t[c, b, a]`. `Z` is the same. ∎

**The answer is `A[p]`.**
- `A[(u, a)]` collects `⊕_b z'_{v,b} Q_t[b][a] = ⊕_{b,c} z'_{v,b} z'_{w,c} x_t[c,b,a]` over the triples with smallest
  group `u`. These are the monomials of `f` in which `(u, a)` is the smallest-group variable, with `z_{u,a}` removed.
- `A[(v, b)]` collects `⊕_a z'_{u,a} Q_t[b][a]`, the monomials with `(v, b)` as the middle variable.
- `A[(w, c)]` collects `⊕_b z'_{v,b} Z_t[c][b] = ⊕_{a,b} z'_{u,a} z'_{v,b} x_t[c,b,a]`, the monomials with
  `(w, c)` as the largest variable.

Together this is `⊕_{i : p ∈ S_i} x_i Π_{S_i \ p} z'`. Since `z_p` occurs at most once per monomial, this equals
`f(z') ⊕ f(z' ⊕ e_p)`.

**Reconstruction.** Fix `x`, `i` and `z`, and put `S = S_i`.

*Step 1.* The output is `⊕_{p ∈ S}(A¹[p] ⊕ A²[p])`.
- Server 1 contributes `⊕_{p∈S} A¹[p] = f(z) ⊕ ⊕_{|U|=1} f(z ⊕ 1_U)`, since `|S| = 3` is odd.
- Server 2 contributes `⊕_{p∈S} A²[p] = f(z ⊕ 1_S) ⊕ ⊕_{|U|=2} f(z ⊕ 1_U)`.
- Together this is `⊕_{U ⊆ S} f(z ⊕ 1_U)`.

*Step 2.* Take one monomial `M_j = Π_{q∈S_j} z_q`.
- If some `q0 ∈ S \ S_j`, pair `U` with `U △ {q0}`. The paired terms are equal and cancel.
- Otherwise `S_j = S`, so `j = i` by injectivity, and `⊕_U Π_{q∈S}(z_q ⊕ [q ∈ U]) = 1`.

So the output is `x_i` for every database, index and coin string: correctness is perfect (`kc = "perfect"`).

## 3. Privacy

`q_1 = z` is uniform, and `q_2 = z ⊕ v` is uniform for every fixed `v`. The servers use no coins. The read
addresses and the answer are fixed functions of `(DS_j, q_j)`. So each server's view has the same distribution for
any two indices: privacy is perfect (`kp = "perfect"`).

## 4. Circuits and exact gate counts

### 4.1 Preprocessing and storage: `S_j`, `G_P,j`

The zero block is `w` stored constants, with no gate. Within each record family `(W', h)`, and at each
position `p`:
- `Y1_{W',h,{o}}[p]` is a database wire, with no gate;
- for `|T'| ≥ 2`, `Y1_{W',h,T'}[p] = Y1_{W',h,T'∖{max T'}}[p] ⊕ x_{t_j}[max T', b, a]` is one XOR gate.

That is `(2^{s_h} − s_h − 1)·L1(W')` gates per family. Summing over `h` and `W'` gives `Π·Σ_{W'} L1(W') = Π·T·K^2`,
because every triple has exactly one largest group. Structure 2 likewise gives `Π·T·K^2`, so `G_P,j = 2·Π·T·K^2`.

The gates compute pairwise distinct linear forms of `x` of size `≥ 2`, so none folds or merges. Each is a stored
output. Replacing one by a constant, an input, a negation or any other wire changes that stored bit for some
database. The tests scan the built store circuits exactly as well (§4.6).

The layout has the zero block, `Σ·m1(W')` blocks for the records of group `W'` and `Σ·m2(U)` for group `U`. That
is `w·(1 + Σ·M)` positions, and the stored length stops after the last record bit. So
`S_j = w·(1 + Σ·M) − (w·m1(g−1) − L1(g−1))`, and `P = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Address subcircuit of a run** (`costs.build_addr_run`). Let the run start at block `s`, in a family with block
size `s_h` and query wires `T_0, …, T_{s_h − 1}` (bit `j` of `T'`).
- **`s_h = 1`.** The base is 0. The offset is the wire `T_0` at every bit position `j` with `bit_j(s) = 1`, and the
  constant 0 elsewhere. So the address is `s` if `T_0 = 1` and 0 if `T_0 = 0`. There are no gates.
- **`s_h ≥ 2`.** The base is the negative constant `s − 1 − 2^{s_h}·η`. The offset is `off = 2^{s_h}·η + T'` if
  `T' ≠ 0` and `off = v` if `T' = 0` (with `η` and `v` from §0). So the address is `s − 1 + T'`, resp. 0. With
  `nz = T_0 ∨ … ∨ T_{s_h−1}` (a chain of `s_h − 1` OR gates), bit `j` of `off` is:
  - `j < s_h`: the wire `T_j` if `bit_j(v_lo) = 0`. Otherwise it is the gate `d_j = T_j ∨ ¬nz`, a single two-input
    gate (truth table `1101`), which equals `T_j` when `T' ≠ 0` and 1 when `T' = 0`;
  - `j ≥ s_h`: the constants `bit_{j−s_h}(η)` and `bit_j(v) = [j = s_h + λ]`. Since `η = 2^λ + h0` with `h0 < 2^λ`,
    the pattern `(0, 1)` never occurs. Equal bits give that constant. The pattern `(1, 0)`, at the 1-bits of `h0`,
    gives the wire `nz`.
- The offset width is the bit length of `2^{s_h}η + 2^{s_h} − 1`.

**Address gates.** All runs of one address group `(V, h)` are built on the same query wires, in both structures. The
builder merges identical gates, so the chain for `nz` and each `d_j` exist once per address group. `nz` is built
only if it is used: either some `d_j` exists, or some run has `h0 ≠ 0`, which happens exactly when the run starts at
`s ≥ 2`. So the group has exactly `A_{V,h}` gates (§0).
- **No folding or merging beyond this sharing.** The gates of one group are distinct functions of `T'`: the
  prefixes of the OR chain, and the `d_j` for distinct `j`. None equals an input wire: `d_j` is 1 at `T' = 0`, and
  each OR is on at least two inputs. No gate has a constant input or two equal inputs. Different address groups
  have disjoint inputs. No NOT node is built.
- **Legality (rules §3).** The offset of each read is a vector of wires: query wires, constant wires, `nz`, or
  `d_j` (fan-out and constants are free). On every execution it holds the unsigned binary value stated above with
  no further decoding. The address `base + off` is 0 or a block of the read's own run, so it lies in
  `[0, ⌈S_j/w⌉)`.

**Reads.** There are `G·M` read nodes.
- Read `(W', h, κ)` addresses either block 0 or a block of `[s, s + 2^{s_h} − 2]` for its own run start
  `s = s1(W', h, κ)`; likewise for structure 2. The run ranges are pairwise disjoint and lie in `[1, ⌈S_j/w⌉)`.
  Here `⌈S_j/w⌉ = 1 + Σ·M`, because `0 ≤ w·m1(g−1) − L1(g−1) < w`.
- So two reads address the same block only when both blocks of query bits are 0, where both address the zero
  block. That happens on some executions and not on others: an adaptive coincidence (rules §5 kind 4).
- When every block of query bits is non-zero (for example `q_1 = 1^m`), the `G·M` addresses are pairwise distinct,
  so `B_j = R_j = G·M` as the worst case.
- The positions used by a read are the record positions of its part: `K^2` per triple, per block `h` and per
  structure, over the parts. So the positions used number at most `2·G·T·K^2`, with equality when all addresses
  are distinct. That is `U_j = 2·G·T·K^2` as the worst case.
- Each used position feeds a fold XOR, or, when `G = 1`, a term AND. Gap positions feed nothing.

**Gates.**
0. Address subcircuits: `A` gates.
1. Folds: `2·(G − 1)·T·K^2` XORs.
2. Terms: `3·T·K^2` ANDs.
3. Output chains: every one of the `m` variables occurs in some triple, so the chains use `3·T·K^2 − m` XORs.

Outside the address subcircuits, no gate has a constant input or two equal inputs, and no two gates share
`(function, inputs)`, so nothing folds or merges. The total is
`T·K^2·(2G − 2 + 3 + 3) − m + A = T·K^2·(2G + 4) − m + A`.

`costs.gp_counts` evaluates the closed forms. They are checked against the built circuits on 130 parameter tuples
(§4.6).

### 4.3 Query: `G_Q = Q(g, k)`

The query circuit `build_query(g, k)` has four parts. All of them track literals: polarities are absorbed into the
consuming gate's truth table (`lg`), constants fold, and identical gates merge. No NOT gate is counted: the builder may record a NOT node internally, but `lg` never returns one as a wire, so none is reachable from an output.

**(a) Unranking block.** (Here `U_j`, `V_j` and `W_j` name role literals. They are unrelated to the server quantity `U_j` of §0.) From the `t` wires it computes:
- the role indicators `U_j = [u = j]` (`j ≤ g−3`), `V_j = [v = j]` (`1 ≤ j ≤ g−2`) and `W_j = [w = j]`
  (`j ≥ 2`);
- the membership literals `M_j = [j ∈ {u, v, w}]`, for the groups with at least two possible roles
  (`1 ≤ j ≤ g − 2`).

It is built in two steps.

*Construction* (`build_unrank3`):
1. Threshold literals `G_j = [t ≥ C(j, 3)]`, each a ripple carry chain of `t + (2^b − C(j, 3))` with OR / AND gates
   for constant bits 1 / 0 (`ge_const`).
2. One-hots `W_j = G_j ∧ ¬G_{j+1}`, with the end cases as literals.
3. The selected constant `C(w, 3)`: one OR chain per bit over the `W_j`.
4. The residual `r1 = t − C(w, 3)` by a ripple-borrow subtractor (`sub_lits`).
5. The same steps for `v` on `r1` with `C(j, 2)`, giving `r2 = r1 − C(v, 2) = u`.
6. Thresholds and one-hots for `u`.
7. `M_j` as the OR of the role literals of group `j`.

*Exact pruning* (`build_unrank3_pruned`). The block's input is only `t`, and its valid inputs are exactly the `T`
values `t < T`. So the circuit is evaluated bit-sliced on all of them, and the procedure repeats the following until
nothing is found:
- `find_removable` visits the reachable gates in increasing node number. For each gate with inputs `a` and `b` it tries,
  in this order: the replacements `0`, `1`, `a`, `¬a`, `b`, `¬b`; then every other reachable non-descendant wire with
  the same value column, in increasing node number, each positive before negated. It returns the first (gate,
  replacement) pair that leaves every block output unchanged on every valid `t`.
- That gate is removed, and the block is rebuilt with folding and merging re-applied (`rebuild`).

This is a deterministic procedure, and its result is the circuit counted. At `(30, 6)` the block has **764**
gates, against 765 before pruning.

Every step preserves all block outputs on every valid input, so the pruned block computes the same functions as the
construction. Moreover:
- its one-hot and membership outputs are checked exactly on every `t < T`: for every `g ≤ 30` in `small_case_test`,
  and at the listed `g = 30` again in `listed_point_certificate`;
- an independent implementation of the exact scan (`_scan`) confirms that nothing is removable.

**(b) Offset decoders.** These are the full decoders of `a` (`DA`), `b` (`DB`) and `c` (`DC`) that the single-role
groups (below) need, each `Dec(k)` gates, where `Dec(1) = 0` and `Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)`;
`Dec(5) = 48` and `Dec(6) = 88`. A decoder no gate uses is unreachable and not counted:
- for `g ≥ 4`, the single-role groups are `j = 0` (role `u`) and `j = g − 1` (role `w`), so `DA` and `DC` are built
  and `DB` is not;
- for `g = 3`, each group has exactly one role (`u`, `v`, `w` for groups 0, 1, 2), so all three decoders are
  built. This is the cube.

**(c) The vector `v`, group by group.** Group `j` has the roles `R_j ⊆ {u, v, w}` it can take: `u` if `j ≤ g − 3`,
`v` if `1 ≤ j ≤ g − 2`, and `w` if `j ≥ 2`.
- **One role** (`j = 0` and `j = g − 1` when `g ≥ 4`; every group when `g = 3`): `v_{j,o} = X_j ∧ D_o`, where `X`
  is the role and `D` its offset decoder. That is `K` gates, except at `g = 3`: there the role literal is the
  constant 1 (`T = 1`), so `v_{j,o} = D_o` with no gate.
- **Two or three roles.**
  1. The selected offset `O_j` (k bits): bit `e` is the OR over the roles `X` of `X_j ∧ off_X[e]`, where `off_u = a`,
     `off_v = b` and `off_w = c`. That is `k(2|R_j| − 1)` gates, and `O_j = 0` when `j ∉ S`.
  2. `D = build_rdecoder(O_j, K)`, the full decoder (`Dec(k)` gates).
  3. `v_{j,0} = M_j ∧ D_0` (1 gate) and `v_{j,o} = D_o` for `o ≥ 1`. A nonzero `O_j` already implies
     membership, so only offset 0 needs `M_j`.

  This gives `k(2|R_j| − 1) + Dec(k) + 1` gates: 107 for two roles and 119 for three at `k = 6`.

**(d) Second query.** `q_2[p] = z_p ⊕ v_p`, one XOR each, `m` gates. `q_1 = z` is wiring. The client state is the
`m` literals `v`.

**Count at the listed point.** Summing parts (a) to (d):

    Q(30, 6) = 764 + 2·88 + (2·64 + 2·107 + 26·119) + 1,920 = 6,296,

which is the number of gates of the built circuit (`costs.GQ`, asserted in the certificates). In general `Q(g, k)`
is the gate count of this procedure. Apart from the unranking block, the parts are given by the closed forms above.

### 4.4 Reconstruction: `G_R = 3m − 1`

- `V_p = A¹[p] ⊕ A²[p]`: `m` gates.
- `v_p ∧ V_p`, with the literal polarity absorbed: `m` gates.
- A balanced XOR tree over the `m` terms: `m − 1` gates.

Exactly three `v_p` are 1, so the output is `⊕_{p ∈ S}(A¹[p] ⊕ A²[p])`, which is `x_i` by §2.

### 4.5 No padding (rules §5)

1. **Kind 1 (stored bits).** Every record position is used on some execution.
   - The block of record `(W', h, T')`, `T' ≠ 0`, is read whenever the block-`h` query bits of group `W'` equal
     `T'`, which happens for every `T'`. Its record positions then feed a fold XOR, or a term AND when `G = 1`.
   - The zero block is read by the reads of the last structure-1 record, `W' = g − 1`, whenever their block of
     query bits is 0. By the range condition that record has a full part (`L1(g − 1) ≥ w`), so all `w` positions
     of the zero block then feed gates. It is the single copy of the empty-subset sum that Lemma 1 needs: each read
     must return `⊕_{c ∈ B_h} z'_{W',c} x` for every query.
   - The only stored positions never used are the interior alignment gaps of §1. Each is followed by a further
     record part, which starts at the next block boundary. These are unused positions that keep later records
     within their blocks, which rules §5 kind 1 exempts. No gap follows the last record: the store ends at its
     last bit.
2. **Kind 2 (message bits).**
   - Query bit `z'_{j,o}` is used in up to three ways:
     - as an input of the address subcircuit of the structure-1 reads of group `j`, if `j ≥ 2`;
     - as an input of the address subcircuit of the structure-2 reads of group `j`, if `j ≤ g − 3`;
     - as an AND input of the terms, if `j ≤ g − 2`.
   - It is not ignored. Take a triple `t` with `j` as its largest group (`j ≥ 2`), the database `{x_t[o, b, a]}`
     and `z'_{v,b} = 1`. Then flipping `z'_{j,o}` changes the block read by `(j, h, κ)`, where `o ∈ B_h`, from part
     `κ` of `Y1_{j,h,T'}` to that of `Y1_{j,h,T' △ {o}}`. So `Q_t[b][a]` flips, and with it `A[(u, a)]`
     (observability argument below). For `j ∈ {0, 1}`, we have `j ≤ g − 2`, so `z'_{j,o}` is the free query input of a term AND
     (`z'_{u,a} ∧ Q_t[b][a]` with `u = j`, or `z'_{v,b} ∧ Q_t[b][a]` with `v = j`). The term-AND witnesses below
     show that flipping it changes an output.
   - Every answer bit `A[p]` is used by the client whenever `p ∈ S_i`, and every `p` lies in some `S_i`.
   - Message bits are pairwise distinct functions. The query bits are distinct coins (XOR a function of the index).
     The answer bits are distinct nonzero polynomials, because their monomial supports are disjoint.
3. **Kind 3 (removable gates and reads).**

   **Reads.** Rules §5 kind 3 names as removable the reads whose output wires feed no gate, read address or
   output. Every read here has its record-position output wires feeding gates. Moreover, every read output is a
   polynomial (below) different from every other wire, the constants and their negations, so no existing wire
   carries its value. The observability argument below shows that each record-position read output reaches an
   answer bit unchanged. No read is removable.

   **Lemma B (a change of block is observed).** Any two distinct blocks of `DS_j` hold different vectors of linear
   forms of `x`. Suppose that on some execution some reads of one address group `(V, h)`, in either structure and
   any of their parts, fetch wrong blocks: read `ρ` fetches `Y_ρ` instead of its correct block `X_ρ ≠ Y_ρ`. Suppose
   also that all other reads are unchanged. Then, for a suitable choice of the query bits outside group `V` and of
   the database, the answer changes.
   - *Distinct contents.* Every record part has record positions 0 and 1. Its length is `w`, or a positive
     remainder `L − (m − 1)w` of a multiple `L` of `K^2`, which is a multiple of `min(K^2, w) ≥ 4`. At positions
     `(0, 1)`:
     - part `κ` of `Y1_{W',h,T'}` holds `(⊕_{c∈T'} x_t[c, b, a], ⊕_{c∈T'} x_t[c, b, a+1])`, where
       `κw = j·K^2 + b·K + a` and `t` is the `j`-th triple with largest group `W'`. `a` is even, since `K` and `w`
       are powers of two;
     - part `κ` of `Y2_{U,h,T'}` holds `(⊕_{a∈T'} x_t[c, b, a], ⊕_{a∈T'} x_t[c, b+1, a])`, where
       `κw = j·K^2 + c·K + b`, and `b` is even;
     - the zero block holds `(0, 0)`.

     Within a structure:
     - different `W'` (or `U`) give different triples, hence disjoint variables;
     - for the same `W'`, different `κ` give different cells `(j, b, a)`;
     - for the same `κ`, different `(h, T')` give different sets of offsets `c`.

     Across the structures, the position-0 forms agree only if both are the same single variable `x_t[c, b, a]`,
     and then the position-1 forms are `x_t[c, b, a+1] ≠ x_t[c, b+1, a]`. Every record form is non-zero.
   - *Observation.* Fix one changed read `ρ`, and let `r ∈ {0, 1}` be a position where `X_ρ` and `Y_ρ` differ. Let
     `δ = X_ρ[r] ⊕ Y_ρ[r]`, a non-zero linear form. For a fixed query the answer is linear in the read outputs, so
     the change of an answer bit is the XOR, over the changed read positions, of `δ`-forms times query
     coefficients. We choose an answer bit and query bits outside group `V` so that only the position `(ρ, r)` has
     coefficient 1.
     - **`ρ` in structure 1** (`W' = V`). Its position `r` is a cell `(t, b, a*)` of a triple `t = (u, v, V)`,
       with `a* = a` or `a + 1`. Set the bits of group `u` to `e_{a*}`, and the bits of every other group except
       `V` to 0. Observe `A[(v, b)]`. Its terms are of three types:
       - (i) `(v, b)` is the middle variable: `z'_{u',a'} ∧ Q_{(u',v,w')}[b][a']`, reading structure-1 records of
         group `w'`. These are changed only for `w' = V`, and then the coefficient `z'_{u',a'}` is non-zero only for
         `u' = u`, `a' = a*`, which is the cell `(t, b, a*)`;
       - (ii) `(v, b)` is the smallest variable: `z'_{v',b'} ∧ Q_{(v,v',w')}[b'][b]`, reading structure-1 records
         of group `w'`. When `w' = V`, the coefficient group `v'` lies strictly between `v` and `V`. So it is
         neither `u` nor `V`, its bits are 0, and the term is 0;
       - (iii) `(v, b)` is the largest variable: `z'_{v'',b''} ∧ Z_{(u'',v'',v)}[b][b'']`, reading structure-2
         records of group `u'' < v < V`, which are unchanged.

       So `A[(v, b)]` changes by exactly `δ`.
     - **`ρ` in structure 2** (`U = V`). Its position `r` is a cell `(t, c, b*)` of a triple `t = (V, v, w)`, with
       `b* = b` or `b + 1`. Set the bits of group `v` to `e_{b*}`, and the bits of every other group except `V` to 0.
       Observe `A[(w, c)]`. Its terms are of three types:
       - `(w, c)` is the largest variable: `z'_{v'',b''} ∧ Z_{(u'',v'',w)}[c][b'']`, reading structure-2 records of
         group `u''`. These are changed only for `u'' = V`, and then the coefficient is non-zero only for
         `v'' = v`, `b'' = b*`, which is the cell `(t, c, b*)`;
       - `(w, c)` is the smallest or middle variable: terms `z' ∧ Q` reading structure-1 records of groups
         `w' > w > V`, which are unchanged.

       So `A[(w, c)]` changes by exactly `δ`.

     A database with `δ(x) = 1` shows the change. Group `V`'s own bits are not touched, so the wrong reads stay as
     they are.

   **Address gates.** An address gate of group `(V, h)` affects the answer only through the addresses of that
   group's reads. By Lemma B it is enough that each replacement by `0`, `1`, an input or a negated input changes
   the offset of some read of the group for some `T'`. With the base fixed, a changed offset is a changed address.
   If it stays in range, it is a different block, whose contents differ by *Distinct contents*. A replacement whose
   address leaves `[0, ⌈S_j/w⌉)` on some
   execution violates rules §3 ("every address must lie in `[0, ⌈S_j/w⌉)` on every execution"), so it is not an
   admissible removal under kind 3. In-range changes are covered by Lemma B. It is also enough that no address
   gate equals another non-descendant wire, or its negation, as a function of `T'`. The group's bits take every
   value. Every other wire is a query input of another position, a constant, or depends non-trivially on some
   variable outside `T'` (a database bit or another query bit), so it differs from every function of `T'` alone.
   Write `p_k = T_0 ∨ … ∨ T_k` (`1 ≤ k ≤ s_h − 1`, `p_{s_h−1} = nz`). The 1-sets are:
   - `{T_i = 1}` for `T_i`;
   - `{T' : T_0 … T_k not all 0}` for `p_k`;
   - `{0} ∪ {T_j = 1}` for `d_j`.

   The replacements are refuted as follows.
   - **Replacements of `d_j`** (inputs `T_j`, `nz`). `d_j` is offset bit `j` of a run with `bit_j(v_lo) = 1`:
     - by `0`, `T_j` or `nz`: differs at `T' = 0`;
     - by `1`: at `T' = e_{j'}`, `j' ≠ j`;
     - by `¬T_j` or `¬nz`: at `T' = e_j`.
   - **Replacements of `p_k`.** Any replacement `f` is a function of `T_0 … T_k`. `p_k`, the OR of two
     non-constant functions of disjoint variables, equals none of the six. At a `T'` with `f(T') ≠ p_k(T')` and
     `T_{k+1} = … = T_{s_h−1} = 0`, `nz` changes value.
     - `nz` exists only if some `d_j` exists or some run has `h0 ≠ 0`. A `d_j` exists only for a run with
       `β_s > 0`, whose `h0 ≥ 1`. So the group has a run with `h0 ≠ 0`.
     - For that run the offset is `2^{s_h}η + T'` when `nz = 1`, and `(T' ∨ v_lo) + 2^{s_h + λ}` when `nz = 0`.
     - The parts above bit `s_h` are `η` and `2^λ`, which differ since `h0 ≠ 0`. So the offset changes.
   - **Distinctness.** Each pair is separated on some `T'` of Hamming weight at most 2:
     - `d_j` against
       - constants: `0`, `e_{j'}`;
       - `T_i`, `p_k`, `nz`: `0`;
       - `¬T_i`: `e_i` if `i = j`, else `e_i + e_j`;
       - `¬p_k`: `e_j` if `j ≤ k`, else `e_0 + e_j`;
       - `d_{j'}`: `e_j`;
       - `¬d_{j'}`: `0`.
     - `p_k` against
       - constants: `0`, `e_0`;
       - `T_i`: `e_i` if `i > k`, else `e_{i'}` with `i' ≤ k`, `i' ≠ i`;
       - `¬T_i`, `¬p_{k'}`: `0`;
       - `p_{k'}` (`k < k'`): `e_{k'}`.
   - `costs.gp_addr_group_test` also checks this mechanically. For every address group of every listed point and
     of `GP_ADDR_CASES` (§4.6), it builds the group's subcircuit with all its runs from both structures, checks
     every address on every `T'` and the count `A_{V,h}`, and runs the exact single-gate scan with the offset bits
     as outputs.

   **Every server wire outside the address subcircuits is a multilinear polynomial over F₂** in the variables `x`
   and `z'`, and every assignment of these is a valid execution (any database, any query string). The address
   gates are functions of one block of query bits and are handled above; every other gate depends on `x`.
   - A structure-1 read output at position `j1·K^2 + b·K + a` of `(W', h)` equals
     `⊕_{c ∈ B_h} z'_{W',c} x_t[c, b, a]`, where `t` is the `j1`-th triple with largest group `W'`. When the block
     of query bits is 0 the zero block is read, and both sides are 0.
   - A structure-2 read output at `j2·K^2 + c·K + b` of `(U, h)` equals `⊕_{a ∈ B_h} z'_{U,a} x_t[c, b, a]`.
   - The fold prefixes are the unions over blocks `h ≤ s` with `s ≥ 1`.
   - The term ANDs compute:
     - `z'_{v,b} Q_t[b][a] = ⊕_c z'_{v,b} z'_{w,c} x_t[c,b,a]`;
     - `z'_{u,a} Q_t[b][a] = ⊕_c z'_{u,a} z'_{w,c} x_t[c,b,a]`;
     - `z'_{v,b} Z_t[c][b] = ⊕_a z'_{u,a} z'_{v,b} x_t[c,b,a]`.
   - The output-chain prefixes are unions of terms.

   **No gate equals a constant, another wire, or another wire's negation.**
   - No polynomial is constant or has a constant term, so none is constant or the negation of another.
   - Distinct wires carry distinct monomial sets:
     - read outputs and fold prefixes carry degree-2 monomials `z'x` over distinct sets: different positions,
       different `(t, ·)` cells, or different unions of blocks. A fold prefix covers at least two blocks, while a
       read output covers one;
     - term ANDs carry degree-3 monomials `z'z'x`. The three kinds differ in which pair of groups the two `z'`
       factors come from, and terms of different `(t, a, b)` or `(t, b, c)` involve different `x` variables;
     - output-chain prefixes are unions of terms. Every term of a chain carries `x` variables that no other term
       of the same chain carries (below), so distinct prefixes of one chain differ. Prefixes of different chains,
       or a prefix against a single term, differ by their `z'` factors or `x` variables;
     - query input wires carry a single degree-1 monomial.
   - Two different multilinear polynomials differ as functions on the cube.

   **Replacement by `0`, `1`, an input or a negated input.** For each gate outside the address subcircuits, choose a database with at most two 1s
   and query bits such that the gate's two inputs take all four value pairs and the gate's value reaches an output
   unchanged.
   - **Observability.** Suppose the database is supported on cells `x_t[·, b, a]` of a single triple `t` and a
     single pair `(b, a)`. Then in the chain of `A[(u, a)]` only the term `z'_{v,b} Q_t[b][a]` involves these
     cells:
     - its other terms come from other triples, or other `b`, as smallest group;
     - from triples `t' = (u', u, w')` in which `(u, a)` is the middle variable;
     - or from triples `t' = (u', v', u)` in which `(u, a)` is the largest variable.

     In the last two cases `t' ≠ t`, because `u` is the smallest group of `t`, so none of those cells lie in `t`.

     So `A[(u, a)]` equals that term, and with `z'_{v,b} = 1` it equals `Q_t[b][a]`. Symmetrically, a database
     supported on `x_t[c, b, ·]` makes `A[(w, c)]` equal to `z'_{v,b} Z_t[c][b]`.
   - **Fold XOR `y = s ⊕ r` of `Q_t[b][a]`**, where `s` is the prefix over blocks `< h` and `r` is the read of
     block `h`. Choose `c_1 ∈ B_0` and `c_2 ∈ B_h`, and put 1s at `x_t[c_1, b, a]` and/or `x_t[c_2, b, a]`, with
     `z'_{w,c_1} = z'_{w,c_2} = 1`. Then `(s, r)` takes all four pairs, and with `z'_{v,b} = 1`, `A[(u, a)]`
     equals `Q_t[b][a]`, whose later fold terms are 0. So `y` reaches `A[(u, a)]` unchanged. An XOR with
     independent inputs differs from `0`, `1`, `s`, `¬s`, `r` and `¬r` at suitable pairs.
   - **Fold XOR of `Z_t[c][b]`.** The same argument applies, with `a_1 ∈ B_0`, `a_2 ∈ B_h`, `z'_{u,a_1} = z'_{u,a_2} = 1`,
     `z'_{v,b} = 1` and output `A[(w, c)]`.
   - **Term AND `z'_{v,b} ∧ Q_t[b][a]`.** `Q_t[b][a]` is set by one database bit `x_t[c, b, a]` with `z'_{w,c} = 1`,
     and the query bit `z'_{v,b}` is free. `A[(u, a)]` equals the AND. An AND with independent inputs differs from
     `0` at `(1,1)`, from `1` at `(0,0)`, from `p` and `¬q` at `(1,0)`, and from `q` and `¬p` at `(0,1)`.
   - **Term AND `z'_{u,a} ∧ Q_t[b][a]`.** The same, observed at `A[(v, b)]`. In that chain, only this term involves
     the cells `x_t[·, b, a]`.
   - **Term AND `z'_{v,b} ∧ Z_t[c][b]`.** `Z_t[c][b]` is set by `x_t[c, b, a]` with `z'_{u,a} = 1`, and the AND is
     observed at `A[(w, c)]`.
   - **Output-chain XOR `y = s ⊕ τ`.** Each term `τ` of a chain involves database cells that no other term of that
     chain involves, as the observability argument shows. Set all query bits to 1, and put one database 1 in a
     cell of an earlier term and/or one in a cell of `τ`. Then `(s, τ)` takes all four pairs, the later terms are
     0, and `y` is the output.

   - **Unranking block.** It is certified exactly on every valid `t` (§4.3a). Any change of one of its outputs on
     some `t` changes `q_2` or `v` for suitable offsets `(a, b, c)`:
     - `U_0` and `W_{g−1}` feed `v_{j,o} = X ∧ D_o` directly.
     - Flipping a role literal of a multi-role group `j` changes `O_j` for offsets with a nonzero bit where the
       old and new values differ. That changes some `v_{j,o}` with `o ≠ 0`.
     - A change of `M_j` is seen at `v_{j,0}` with `O_j = 0`. This happens when `j ∉ S`, or when `j` takes
       offset 0.

     So the block's irredundancy carries over to the whole query circuit.
   - **The rest of the query circuit.** It is certified at the listed point by
     `listed_point_client_certificate` on 10,752 valid executions: 5,376 indices that put every variable in every
     role it can take, each with coins `0` and `1^m`. On these executions the certificate also checks
     `q_2 = z ⊕ v` and the state. Every replacement of every gate outside the block is refuted, including
     replacement by `0`, `1`, `a`, `¬a`, `b`, `¬b`, or any non-descendant wire or its negation.
   - **Reconstruction circuit.** It is certified the same way on 37,632 valid executions. For each listed index
     these are: coins `0`, `1^m`, `e_{p_u}` and `e_{p_v}` with database `{i}`; and coins `0` with database `{i}`
     moved by one in `a`, in `b` or in `c`. The output equals `x_i` on all of them.
   - **Small cases.** The exhaustive and witness scans of §4.6 apply the same standard to the query and
     reconstruction circuits, and to the new store and answer circuits (items 6–8).
4. **Kind 4 (static duplicate reads).** Two reads address the same block only when both address the zero block,
   on executions where both blocks of query bits are 0. On other executions, for example when both are non-zero,
   they differ. These coincidences are adaptive, which rules §5 kind 4 excludes from padding (§4.2).
5. **Kind 5.** The errors are zero.

### 4.6 Cost script and tests

`costs.py` builds every circuit gate by gate, using a builder that folds constants and merges identical gates
exactly like `checkers/reference_circuits.py`. All server builders take the block width `w` as a parameter. The
theorem uses `w = 32768`, and the tests use the same code at small `w`. There are three sandbox modes, each under
the 120 s limit.

**`small_case_test`** (under 120 s). Client side:
1. **Unranking.** The pruned block for every `g = 3, …, 30` on every `t < C(g, 3)`: role one-hots and membership
   are exact, and `_scan` finds 0 removable gates.
2. **Exhaustive protocol at `(g, k) = (3, 1)`.** Every index, every coin string and every database: 131,072
   executions run through the built query circuit, the direct answers of both servers, and the built reconstruction
   circuit. The test asserts `q_2 = z ⊕ v`, the state, and the output `x_i`. (The precomputed answer circuit is
   tested separately in items 6–8.) Exact scans of the query and reconstruction circuits find 0 removable
   gates.
3. **Exhaustive query circuit (rules §8.5), `exhaustive_query`.** The built query circuit, from the same
   `build_query` code that builds the listed circuit, is evaluated on **every valid index `i < n0` and every coin
   string `z ∈ {0,1}^m`**. It is compared with the direct definition: state `v = 1_{S_i}`, computed from `coords`,
   and `q_2 = z ⊕ v`. The cases `EXHAUSTIVE_QUERY_CASES` are `(3,1)`, `(4,1)`, `(5,1)`, `(6,1)`, `(7,1)`, `(3,2)`,
   `(4,2)` and `(5,2)`, for 693,461,504 executions in total.
   - They contain one-, two- and three-role groups.
   - Decoders run in both the base case (`k = 1`) and the recursive case (`k = 2`).
   - The unranking block is pruned with removals.

   **Branch coverage.** `listed_point_certificate` traces `costs.py` at the level of source arcs (function,
   previous line, line) while `build_query` builds each circuit from scratch, with caches cleared so the
   unranking block is constructed and pruned again.
   - The arcs of the listed build must be a subset of the union of the arcs of the exhaustive-case builds;
     otherwise the mode fails.
   - At `(30, 6)`, the 427 listed arcs are all among the 456 arcs of the exhaustive cases. So between them the
     exhaustively tested cases exercise every branch of the code that the listed circuit uses. This includes
     the recursive decoder branch, every branch of `ge_const`, `sub_lits`, `onehot_from_thresholds` and
     `select_const_bits`, and the removal branch of the pruning loop.
   - `(7, 1)` and `(4, 2)` alone already cover every listed arc.
4. **Witness protocol** at `(4,1)`, `(5,1)`, `(6,1)`, `(4,2)`, `(5,2)`, `(7,2)`, `(9,1)` and `(6,3)`, with 413,840
   executions:
   - every index;
   - coins `0`, `1^m` and pseudo-random strings;
   - databases `{}`, `{i}`, the three one-coordinate neighbours of `i`, the next triple, and `{i, neighbour}`.

   All outputs are correct, and the query and reconstruction circuits are certified.
5. **Client closed forms.** `G_R` is checked against the built circuit on 27 parameter pairs.

Server side (the new precomputed store and answer circuits):

6. **Exhaustive** at `(g, k, G, w) = (3, 1, 2, 2)` and `(3, 1, 1, 2)`, on every query and every database (32,768
   executions). The test:
   - preprocesses with the built store circuit, checking `G_P` and `S`, and that the store ends at a record bit;
   - evaluates every read's address subcircuit inside the built answer circuit on every value of its block of
     query bits (`gp_check_addresses`). Each address must be 0 for `T' = 0` and `s + T' − 1` otherwise, within
     `[0, ⌈S/w⌉)`, and the run ranges must be pairwise disjoint and start at block 1;
   - reads the blocks at those addresses;
   - evaluates the built answer circuit, checking `G_A` (with the address gates), `R` and `U`;
   - compares with the direct definition of `A[p]`;
   - runs the exact scans of the answer circuit and of the store circuit over all these executions.
7. **Linearity-exhaustive** at `(3,1,1,2)`, `(4,1,2,2)`, `(4,1,1,8)`, `(5,1,2,4)`, `(3,2,2,4)`, `(3,2,3,8)`,
   `(3,2,4,2)`, `(4,1,2,16)` and `(5,1,1,2)`. These include `G = 1`, `G = K` (blocks of size 1), unequal blocks,
   multi-block folds, interior gaps, a truncated final block, and address groups shared by both structures
   (`g = 5`, group `V = 2`, at `(5,1,2,4)` and `(5,1,1,2)`).
   - For a fixed query, the read addresses are fixed. The stored records, the read outputs and the answer are
     linear in `x` over F₂: every read returns stored bits that are linear forms of `x`, and every answer gate
     outside the address subcircuits is an XOR of such wires or an AND with a query bit.
   - So every query against the zero database and against each of the `n0` unit databases certifies the answer on
     every database.
   - This is 990,528 executions, with the same checks and the exact scans over them.
8. **Sampled** at `(4,2,2,16)`, `(4,2,3,8)`, `(5,2,2,32)`, `(6,1,2,8)`, `(4,3,3,64)`, `(5,2,4,16)`, `(7,1,2,4)`,
   `(4,3,8,8)` and `(6,2,4,4)`. Each runs `2 + 160 + n0 + 2m` structured and random executions, 9,438 in all, with
   the same checks and scans.
9. **Server closed forms.** `S`, `R`, `B`, `U`, `G_A` (with `A`) and `G_P` equal the built circuits' values on 130
   tuples: `(g, k) ∈ {3, …, 7} × {1} ∪ {3, …, 6} × {2}` (those with `n0 ≤ 2000`), every `G`, and
   `w ∈ {2, 4, 8, 16, 64}`. Every read address is checked as in item 6.
   - `costs.gp_counts` evaluates the §0 expressions directly, with `Σ`, `Π`, `M` and `A`.
   - The test compares them with the built layout and circuits. It asserts that the store ends at a record bit,
     and that the read-output wires feeding gates number exactly `U`.
10. **Address subcircuits** (`gp_addr_group_test`) for every address group of `GP_ADDR_CASES` = `(9,2,1,8)`,
    `(9,2,2,8)`, `(8,3,3,16)`, `(8,3,2,4)` and `(7,3,1,4)`, on every `T'`: addresses, counts `A_{V,h}` and the
    exact scan, with many runs per group from both structures. This is 2,424 group evaluations.

Some small cases have `L1(g − 1) < w`, outside the theorem's range. They run the same code and check the same
formulas.

**`listed_point_certificate`** (under 120 s) runs `gp_addr_group_test` on every address group of the 3 listed
points (3,840 / 3,840 / 5,040 group evaluations, `A = 0 / 2,880 / 3,180`, no removable gate). It also runs the
branch-coverage certificate above, the unranking-block
certificate (`listed_point_unrank_certificate`, §4.3a), the query certificate (`listed_point_client_certificate`)
and the reconstruction certificate (`listed_point_reconstruct_certificate`) of §4.5. **`size`** emits the 3 native
points.

The store and answer circuits at the listed points (between `10^8` and `10^13` gates) are not built. Their counts at
the listed points are the closed forms proved for all parameters in §4.1–§4.2, and the tests confirm them on the
small instances.

## 5. The cost theorem

Collecting §4, each server has the quantities of §0. The client has `G_Q = Q(g, k)` and `G_R = 3m − 1`. Correctness
and privacy are perfect.

## 6. Native points

The client parameters are `(g, k) = (30, 6)`:
- `K = 64`, `T = C(30, 3) = 4,060` and `m = 1,920`;
- `n0 = 4,060·262,144 = 1,064,304,640 ≥ 10^9`, a pad conversion (rules §5.1);
- `G_Q = 6,296` and `G_R = 5,759`, so `L = 12,055`;
- `C_q,j = C_a,j = 1,920`, so `C = 3,840`.

On the server side, `M = 1,040`: `Σ m1 = 520` and `Σ m2 = 520`. The final record, `W' = 29`, has
`L1(29) = 1,662,976 = 50·w + 24,576 ≥ w`, so the stored length ends 8,192 positions before the end of the last block.
Also `T·K^2 = 16,629,760` and `U_j = 2·G·16,629,760`. There are `30·G` address groups.
- At `G = 64` (blocks of size 1) there are no address gates.
- At `G = 32` each group has `A_{V,h} = 3`: `J = {0, 1}` and one OR.
- At `G = 22` each group of block size 3 has 5 gates and each of size 2 has 3.

| id | `G` | block sizes | `R_j = B_j` | `S` | `G_A` | `A` | `G_P` | `W` | `P` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `gtpz_g30_k6_G64` | 64 | 64×1 | 66,560 | 2,181,062,656 | 2,195,126,400 | 0 | 0 | 4,376,164,480 | 2,181,062,656 |
| `gtpz_g30_k6_G32` | 32 | 32×2 | 33,280 | 3,271,581,696 | 1,130,824,640 | 2,880 | 1,064,304,640 | 2,221,343,680 | 4,335,886,336 |
| `gtpz_g30_k6_G22` | 22 | 20×3 + 2×2 | 22,880 | 4,975,517,696 | 798,229,740 | 3,180 | 2,727,280,640 | 1,547,961,580 | 7,702,798,336 |

**Headline point** (the declared `depir_point` check): `gtpz_g30_k6_G32`, with 32 blocks of 2 offsets, so `Σ = 96`
and `Π = 32`:
- `R_j = 32·1,040 = 33,280`;
- `S = 32768·(1 + 96·1,040) − 8,192 = 3,271,581,696`;
- `G_A = 16,629,760·68 − 1,920 + 2,880 = 1,130,824,640`;
- `G_P = 2·32·16,629,760 = 1,064,304,640`.

| W | S | C | L | P |
|---|---|---|---|---|
| 32768·33,280 + 1,130,824,640 = 2,221,343,680 | 3,271,581,696 | 3,840 | 12,055 | 4,335,886,336 |

All 3 points satisfy `5·10^8 ≤ S ≤ 10^14` (rules §4.3).

## 7. Relation to published work

- **The scheme.** A degree-3 polynomial two-server scheme with discrete partial derivatives as answers, in the
  line of:
  - Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 / J. ACM 1998);
  - Beimel, Ishai, Kushilevitz and Raymond;
  - Woodruff and Yekhanin (CCC 2005).

  It is instantiated on the monomials of the 3-subsets of `g` groups of `2^k` variables, with the client of the
  group-triple scheme.
- **The preprocessing.** Beimel, Ishai and Malkin (*Reducing the Servers' Computation in Private Information
  Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004): the servers store the XOR of every subset
  of every block of coordinates, and replace AND/XOR steps by lookups.
- **The precomputed layout.** That of submission 0c5de75a by the same solver (the group-triple layout of e6abe552
  at `(30, 6)`), restated here.
- **What is new here.**
  - The read address is computed (rules §3). The per-family empty-subset records are replaced by one shared zero
    block, and each read is redirected to it when its block of query bits is 0. The address subcircuit of each
    `(variable group, block)` has at most `2s_h − 1` gates, which are shared by the runs of both structures. It
    uses no NOT gate, because of the choice `η = 2^λ + h0`.
  - At `G = 32` and `G = 22` storage drops from `w·Σ_h 2^{s_h}·M` to `w·(1 + Σ_h (2^{s_h} − 1)·M)` (less the final
    tail). That is `S = 3,271,581,696` against 4,362,067,968, and `S = 4,975,517,696` against 5,725,216,768 for the
    same parameters in 0c5de75a, with `W` larger by 2,880, resp. 3,180 address gates.
  - At `G = 64` the redirect needs no gate, and no preprocessing gates exist. This gives `W = 4,376,164,480` at
    `S = 2,181,062,656`, with `L = 12,055` and `C = 3,840`. For comparison, the group-triple scheme at `(30, 6)`
    itself (submission 9d5792aa) has `W = 5,373,073,536` at `S = n0`.

No asymptotic claims are made. All counts are exact: closed forms, and the procedure-defined `Q(g, k)` of §4.3.
