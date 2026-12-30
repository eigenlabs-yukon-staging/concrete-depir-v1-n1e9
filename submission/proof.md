# The group-triple cubic scheme at (g, k) = (30, 6): two-server PIR with L = 12,055 gates and C = 3,840 bits at n = 10^9

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the one native point (§6). No
> prior results are cited.

**Notation.**
- `w = 32768`. Bits are XOR-ed over F₂, and `e_p` is the unit vector at position `p`.
- `C(a, b)` is a binomial coefficient.
- A **literal** is a wire or its negation, written `(u, 1)` / `(u, 0)`.
- A gate is any two-input Boolean function (cost 1); wires, fan-out and constants are free (rules §3).
- A chain or tree of `t` terms uses `t − 1` two-input gates.

## 0. The theorem

**Parameters.** Integers `g ≥ 3` and `k ≥ 1`. Put:
- `K = 2^k`;
- `T = C(g, 3)`;
- `m = g·K` (the number of variables);
- `n0 = T·K^3` (the database size).

**Theorem.** For all such `(g, k)` there is a two-server PIR scheme for `n0`-bit databases with **perfect
correctness** and **perfect privacy**. Both servers are identical, and each has exactly:

| Quantity (each server) | Value |
|---|---|
| `S_j` | `n0` |
| `R_j` = `B_j` | `⌈n0/w⌉` |
| `U_j` | `n0` |
| `G_A,j` | `T·(4K^3 + 3K^2) + C(g − 1, 2)·K^2 − m` |
| `G_P,j` | `0` |
| `C_q,j` = `C_a,j` | `m` |

The client has:
- `G_Q = Q(g, k)`, the number of gates of the query circuit of §4.3 that feed an output. This is a
  procedure-defined count (rules §3, §8), computed by `costs.GQ`.
- `G_R = 3m − 1`.

The scored costs are therefore:

    W = w·⌈n0/w⌉ + G_A,   S = n0,   C = 2m,   L = Q(g, k) + 3m − 1,   P = n0.

For `g = 3` the scheme is exactly the CGKS three-dimensional cube with three equal sides.

## 1. The scheme

**Index layout.**
- The index `i < n0` arrives as `ℓ = ⌈log₂ n0⌉` wires.
- Write `i = t·K^3 + c·K^2 + b·K + a` with `a, b, c < K` and `t < T`. Then `a`, `b` and `c` are the low `3k`
  wires (pure wiring), and `t` is the remaining `ℓ − 3k = ⌈log₂ T⌉` wires.
- `t` is the colex rank of a 3-subset `{u < v < w}` of `[g]`: `t = u + C(v, 2) + C(w, 3)`. This is a bijection
  between `[T]` and the 3-subsets.
- The `m` variables are `z_{j,o}` for a group `j < g` and an offset `o < K`, at position `p = j·K + o`.
- The index's **variable set** is `S_i = {(u, a), (v, b), (w, c)}`: three variables in three distinct groups.
- The map `i ↦ S_i` is injective. The three groups determine `t`; within each group, the offset in the smallest,
  middle and largest group determines `a`, `b` and `c` respectively.

**Polynomial.** `f(z) = ⊕_{i < n0} x_i · Π_{q ∈ S_i} z_q`, a homogeneous multilinear polynomial of degree 3 in `m`
variables.

**Stored structure (both servers).** The database itself, `DS_j = x`.

**Query.**
- The client draws `z` uniformly from `{0,1}^m` (`m` coins).
- It computes `v = 1_{S_i}` (weight 3).
- It sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2, and keeps `v` as its state.

**Answer.** Server `j` receives `z'` and returns, for every position `p < m`, the bit

    A[p] = f(z') ⊕ f(z' ⊕ e_p) = ⊕_{i : p ∈ S_i} x_i · Π_{q ∈ S_i \ {p}} z'_q .

That is `m` bits. The second form holds because each monomial contains `z_p` at most once.

**Reconstruction.** With answers `A¹` (from server 1) and `A²` (from server 2), the client outputs
`⊕_p v_p ∧ (A¹[p] ⊕ A²[p])`.

## 2. Correctness

Fix `x`, `i` and `z`, and put `S = S_i`.

**Step 1: the output is a sum over the corners of the cube `{z ⊕ 1_U : U ⊆ S}`.**
- The output is `⊕_{p ∈ S} (A¹[p] ⊕ A²[p])`.
- From server 1: `⊕_{p∈S} A¹[p] = ⊕_{p∈S} (f(z) ⊕ f(z ⊕ e_p)) = f(z) ⊕ ⊕_{|U| = 1} f(z ⊕ 1_U)`, because
  `|S| = 3` is odd.
- From server 2: `⊕_{p∈S} A²[p] = f(z ⊕ 1_S) ⊕ ⊕_{p ∈ S} f(z ⊕ 1_{S \ {p}}) = f(z ⊕ 1_S) ⊕ ⊕_{|U| = 2} f(z ⊕ 1_U)`.
- Together, the output is `⊕_{U ⊆ S} f(z ⊕ 1_U)`.

**Step 2: only the monomial of `i` survives.** By linearity, take one monomial `M_j = Π_{q ∈ S_j} z_q`:
- If some `q0 ∈ S \ S_j`, pair `U` with `U △ {q0}`. `M_j` does not depend on `z_{q0}`, so the paired terms are
  equal and cancel.
- Otherwise `S ⊆ S_j`, and since both sets have 3 elements, `S_j = S`, so `j = i` by injectivity. Then
  `⊕_U Π_{q ∈ S} (z_q ⊕ [q ∈ U]) = Π_{q ∈ S} (z_q ⊕ (z_q ⊕ 1)) = 1`.

Hence the output is `x_i` for every database, index and coin string: correctness is perfect (`kc = "perfect"`).

## 3. Privacy

- `q_1 = z` is uniform. `q_2 = z ⊕ v` is uniform for every fixed `v`.
- The servers use no coins.
- Each server reads every block at constant addresses, and its answer is a function of `DS_j` and its query.

So each server's view has the same distribution for any two indices: privacy is perfect (`kp = "perfect"`).

## 4. Circuits and exact gate counts

### 4.1 Storage

`DS_j = x` (wiring): `S_j = n0` and `G_P,j = 0`. Block `r` holds stored positions `[r·w, (r+1)·w)`; positions at or
beyond `S_j` in the last block read as zeros and are unused. At the listed point `n0 = 32,480·w` exactly.

### 4.2 Answer: `G_A,j = T(4K^3 + 3K^2) + C(g−1, 2)K^2 − m`

The circuit has `⌈n0/w⌉` reads at the distinct constant addresses `0, 1, …`, so `R_j = B_j = ⌈n0/w⌉`, and every
stored bit feeds a gate, so `U_j = n0`.

It processes the triples `t = (u, v, w)` in colex order and writes `X(a, b, c) = x_{t·K^3 + c·K^2 + b·K + a}`. For
each triple:
1. `Q[b][a] = ⊕_c z'_{w,c} ∧ X(a, b, c)`: `K^3` ANDs and `K^2(K − 1)` XORs.
2. `A`-terms of the variables `(u, a)`: `z'_{v,b} ∧ Q[b][a]` for every `(a, b)`. These are `K^2` ANDs, and
   `⊕_b z'_{v,b} Q[b][a] = ⊕_{b,c} z'_{v,b} z'_{w,c} X(a, b, c)`.
3. `A`-terms of `(v, b)`: `z'_{u,a} ∧ Q[b][a]`, another `K^2` ANDs.
4. `A`-terms of `(w, c)`: `μ_{uv}[b][a] ∧ X(a, b, c)`, which is `K^3` ANDs. Here
   `μ_{uv}[b][a] = z'_{u,a} ∧ z'_{v,b}` is built once per group pair `(u, v)` and shared by all `w > v`.
   - The pairs that occur are `u < v ≤ g − 2`.
   - That gives `C(g − 1, 2)·K^2` AND gates in total.

Each output `A[p]` is one XOR chain over all its terms, from all triples in colex order. The number of terms is:
- `K` per triple for each `(u, a)` (over `b`);
- `K` for each `(v, b)` (over `a`);
- `K^2` for each `(w, c)` (over `(a, b)`).

Every variable occurs in some triple, so the chains use `T(2K^2 + K^3) − m` XORs. Summing:

    T(K^3 + K^2(K−1) + 2K^2 + K^3) + C(g−1, 2)K^2 + T(2K^2 + K^3) − m = T(4K^3 + 3K^2) + C(g−1, 2)K^2 − m.

**No folding or merging.** No gate has a constant input or two equal inputs, and no two gates share
`(function, inputs)`, so nothing folds or merges.

**Correctness of the outputs.** `A[(u,a)]` collects exactly the monomials with `p = (u, a)` as the smallest-group
variable, `A[(v,b)]` those with `p` as the middle variable, and `A[(w,c)]` those with `p` as the largest. Together
this is `⊕_{i : p ∈ S_i} x_i Π_{S_i \ p} z'`.

`costs.GA` evaluates the closed form. It is checked against the built circuit on 27 parameter pairs with
`n0 ≤ 20,000` (§4.6). At `g = 3` it equals the cube count `4K^3 + 4K^2 − 3K`.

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

1. **Kind 1.** Every stored bit `X(a, b, c)` feeds the AND `z'_{w,c} ∧ X` on every execution.
2. **Kind 2.**
   - Every query bit `z'_q` feeds gates whose output it changes: for example `z'_{w,c}` in step 1 of the triples
     containing `w`, and every variable belongs to some triple.
   - Every answer bit `A[p]` is used by the client whenever `p ∈ S_i`, and every `p` lies in some `S_i`.
   - Message bits are pairwise distinct functions. The query bits are distinct coins (XOR a function of the index).
     The answer bits are distinct nonzero polynomials, because their monomial supports are disjoint.
3. **Kind 3.**
   - **Server circuit.** Every gate computes a distinct nonzero multilinear polynomial over F₂ in the variables
     `x` and `z'`. None has a constant term, and every assignment of `(x, z')` is a valid execution (any database,
     any query string). Hence no gate equals a constant, another wire, or another wire's negation. For the
     single-gate replacements:
     - **Witness executions.** Every path from a gate to an output passes only through XOR gates and through
       ANDs whose other input is a query bit, or (only for `μ`) a database bit. Fix all query bits to 1 except
       those named below, and set that database bit as stated. Then flipping a
       gate's value flips the output it feeds, because XOR chains are linear. So it is enough to show that the
       gate's two inputs `(α, β)` take all four values on such executions. Then the gate differs from each of
       `0`, `1`, `α`, `¬α`, `β` and `¬β` on some execution where the difference reaches an output. Write
       `X(a,b,c)` for the stored bit of triple `(u,v,w)` at offsets `(a,b,c)`, and use databases with at most two
       1s:
       - *Step-1 AND `z'_{w,c} ∧ X(a,b,c)`*: the inputs are the free query bit `z'_{w,c}` and the database bit
         (a database `{}` or `{i}`). The path runs through `Q[b][a]`, then the AND with `z'_{v,b} = 1`, then the
         chain of `A[(u,a)]`.
       - *Step-1 XOR `s ⊕ t`*, with `t = z'_{w,c} X(a,b,c)` and `s` the prefix over `c' < c`: the databases
         drawn from `{X(a,b,0), X(a,b,c)}` give all four `(s, t)`.
       - *Steps 2–3 ANDs `z'_{v,b} ∧ Q[b][a]` and `z'_{u,a} ∧ Q[b][a]`*: the query bit is free, and
         `Q[b][a] = X(a,b,0)` when the database is `{}` or `{X(a,b,0)}`.
       - *Pair AND `μ = z'_{u,a} ∧ z'_{v,b}`*: both inputs are free query bits. It is built only for
         `v ≤ g − 2`, so the triple `(u, v, v+1)` exists. Use the database `{X(a,b,0)}` of that triple and
         `z'_{v+1,0} = 1`. Then `μ` reaches `A[(v+1, 0)]`.
       - *Step-4 AND `μ ∧ X(a,b,c)`*: `μ` is set by `z'_{u,a}` and `z'_{v,b}`, and the database bit is free.
       - *Output-chain XOR `s ⊕ t`*: every term of an output chain contains database bits that no other term of
         the same chain contains. With all query bits 1, setting one such bit of an earlier term and/or one of
         the term `t` gives all four `(s, t)`.

       Equality with another existing wire or its negation is excluded by the polynomial-distinctness argument
       above.
     - **Mechanical check.** The exhaustive scan at `(3, 1)` (all queries and all databases) and the witness
       scans at four larger pairs confirm this (§4.6).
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
   - **Small cases.** The exhaustive and witness scans of §4.6 apply the same standard to all three circuits.
4. **Kind 4.** The read addresses are distinct constants.
5. **Kind 5.** The errors are zero.

### 4.6 Cost script and tests

`costs.py` builds every circuit gate by gate. Its builder folds constants and merges identical gates exactly like
`checkers/reference_circuits.py`. It has three sandbox modes, each well under the 120 s limit.

**`small_case_test`** (about 65 s):
1. **Unranking.** The pruned block for every `g = 3, …, 30` on every `t < C(g, 3)`: role one-hots and membership
   are exact, and `_scan` finds 0 removable gates.
2. **Exhaustive protocol at `(g, k) = (3, 1)`.** Every index, every coin string and every database: 131,072
   executions run through the built query circuit, the direct answers of both servers, and the built reconstruction
   circuit. The test asserts `q_2 = z ⊕ v`, the state, and the output `x_i`. The built answer circuit matches the
   definition on every query and database (16,384 executions). Exact scans of all three circuits find 0 removable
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
5. **Answer circuit** at `(4,1)`, `(5,1)`, `(4,2)` and `(5,2)`: random databases, sparse databases, and every unit
   database, 1,648 executions in total. It matches the definition and is certified by the exact scan.
6. **Closed forms.** `G_A` and `G_R` against built circuits on 27 parameter pairs.

**`listed_point_certificate`** (about 60 s) runs the branch-coverage certificate above, the unranking-block certificate (`listed_point_unrank_certificate`,
§4.3a), the query certificate (`listed_point_client_certificate`) and the reconstruction certificate
(`listed_point_reconstruct_certificate`) of §4.5. **`size`** emits the native point.

The answer circuit at the listed point (about `4.1·10^9` gates) is not built. Its count is the closed form of §4.2,
built and checked at small parameters with the same code.

## 5. The cost theorem

Collecting §4, each server has:
- `S_j = U_j = n0`, `R_j = B_j = ⌈n0/w⌉`;
- `G_A,j` as in §4.2, `G_P,j = 0`, `C_q,j = C_a,j = m`.

The client has `G_Q = Q(g, k)` and `G_R = 3m − 1`. Correctness and privacy are perfect.

## 6. Native point

There is one native point, `(g, k) = (30, 6)` (id `gt_g30_k6`). Its parameters are `K = 64`,
`T = C(30, 3) = 4,060`, `m = 1,920`, and `n0 = 4,060·262,144 = 32,480·32,768 = 1,064,304,640 ≥ 10^9` (pad conversion, rules
§5.1). The per-server and client values are:

| Quantity | Value |
|---|---|
| `R_j = B_j` | `32,480` |
| `S_j = U_j` | `1,064,304,640` |
| `G_A,j` | `4,060·(1,048,576 + 12,288) + 406·4,096 − 1,920 = 4,308,768,896` |
| `C_q,j = C_a,j` | `1,920` |
| `G_Q` | `6,296` |
| `G_R` | `5,759` |

Scored costs at `n = 10^9`:

| W | S | C | L | P |
|---|---|---|---|---|
| 32,768·32,480 + 4,308,768,896 = 5,373,073,536 | 1,064,304,640 | 3,840 | 12,055 | 1,064,304,640 |

All side conditions and the storage limits of rules §4.3 hold (`5·10^8 ≤ S ≤ 10^14`). No direct sums are nominated.

## 7. Relation to published work

- **Background.** Degree-3 polynomial schemes are the classical route to two-server PIR with `O(n^{1/3})`
  communication:
  - the cube scheme of Chor, Goldreich, Kushilevitz and Sudan (FOCS 1995 / J. ACM 1998);
  - the polynomial-interpolation view of Beimel, Ishai, Kushilevitz and Raymond, and of Woodruff and Yekhanin
    (CCC 2005), in which servers return a value and partial derivatives;
  - the finite-difference construction of Henzinger and Ragavan, which the challenge starter uses with `D = 3` at
    larger `m`.

  The answer `A[p] = f(z) ⊕ f(z ⊕ e_p)` is a discrete partial derivative. The reconstruction is the third mixed
  difference.
- **What is new here.**
  - *Monomial family.* The scheme uses monomials taken from the 3-subsets of `g` groups of `2^k` variables. This
    interpolates between the cube (`g = 3`) and all 3-subsets of `[m]`. At `(58, 5)` the packing gets `C` within 2% of the full 3-subset
    family. At the listed `(30, 6)`, the larger groups (`K = 64`) cut the per-group selection and predecoding
    overhead, and the smaller `g` cuts the unranking block from 1,798 to 764 gates. This trades `C = 3,840` (+3.4%) for
    `L = 12,055` (−10.7%) against `(58, 5)`. Meanwhile the
    index's offsets stay pure wiring and only a 15-bit rank needs unranking.
  - *Server circuit.* It shares each `γ`-fold between two derivative families and shares the pair products
    `z_{u,a} z_{v,b}` across all third groups, for `G_A ≈ 4.1·n0`.
  - *Client.* The selected-offset decoders with membership gating give `G_Q = 6,296`, and the XOR-select
    reconstruction gives `G_R = 5,759`.
  - *Proof machinery.* The exact pruning procedure for the restricted-range unranking block, and the
    irredundancy certificates.

  No new asymptotic claim is made.
