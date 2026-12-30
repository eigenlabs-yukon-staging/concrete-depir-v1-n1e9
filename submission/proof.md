# The cube scheme with precomputed subset sums (CGKS dimension 3 + BIM preprocessing): C = 6,004, L = 15,295

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no upper bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the 18 native points
> (§6).

Notation:
- `w = 32768`, and bits are XOR-ed over F₂.
- `e_t` is the unit vector with a single 1 at position `t`.
- A *literal* is a wire `u` or its negation; `(u, 1)` means `u` and `(u, 0)` means `¬u`.
- A gate is any two-input Boolean function and costs 1. Wires, fan-out and constants are free (rules §3).
- Every "chain" or "tree" of `s` terms below uses exactly `s − 1` two-input gates.

## 0. The theorem

**Parameters and range.** Integers `k1 ≥ 1`, `k2 ≥ 1`, `K3 ≥ 2` and `t ≥ 2`.
- Put `K1 = 2^{k1}`, `K2 = 2^{k2}`, `k3 = ⌈log₂ K3⌉` and `n0 = K1·K2·K3`.
- The pair `(k3, K3)` must be **admissible**, exactly as in the cube scheme (submission 887b6a14), defined
  recursively:
  - `(1, 2)` is admissible.
  - For `k ≥ 2` and `2^{k−1} < K ≤ 2^k`, put `lo = ⌈k/2⌉`, `hi = k − lo`, `K_hi = ⌈K/2^{lo}⌉` and
    `ρ = K − (K_hi − 1)·2^{lo}`. Then `(k, K)` is admissible iff `ρ ≥ 2`, `(ρ = 2^{lo} or K_hi ≥ 3)`, and
    `(hi, K_hi)` is admissible.

**Layout constants.**
- `m1 = ⌈K1K2/w⌉` and `m2 = ⌈K2K3/w⌉`.
- The coordinates `c ∈ [K3]` are cut into `G1 = ⌈K3/t⌉` consecutive groups. All have size `t` except possibly the
  last, of size `K3 − (G1 − 1)t`. Likewise the coordinates `a ∈ [K1]` are cut into `G2 = ⌈K1/t⌉` groups.
- Write `Σ1 = Σ_{groups g of c} 2^{t_g}` and `Σ2 = Σ_{groups g of a} 2^{t_g}`, and
  `Π1 = Σ_g (2^{t_g} − t_g − 1)` and `Π2` likewise, where `t_g` is the size of group `g`.

**Theorem.** For every parameter tuple in this range there is a two-server PIR scheme for `n0`-bit databases with
**perfect correctness** (`ε_c = 0`) and **perfect privacy** (`ε_p = 0`). Both servers are identical, and their
circuits have exactly

| Quantity | Value (each server `j = 1, 2`) |
|---|---|
| `S_j` | `w·(m1·Σ1 + m2·Σ2) − (w·m1 − K1K2)` |
| `R_j = B_j` | `G1·m1 + G2·m2` |
| `U_j` | `G1·K1K2 + G2·K2K3` |
| `G_A,j` | `(G1 + 3)·K1K2 + G2·K2K3 + (K2 − 1)·K3 − K1 − K2` |
| `G_P,j` | `Π1·K1K2 + Π2·K2K3` |
| `C_q,j = C_a,j` | `K1 + K2 + K3` |

and the client has exactly the cube scheme's counts:

    G_Q = Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3,
    G_R = 3·(K1 + K2 + K3) − 1,

where:
- `RDec(1, 2) = 0`;
- for admissible `(k, K)` with `k ≥ 2`, `RDec(k, K) = K + RDec(lo, 2^{lo}) + RDec(hi, K_hi)`;
- `Dec(k) = RDec(k, 2^k)`.

The scored costs are `W = w·R_j + G_A,j`, `S = S_j`, `C = 2(K1 + K2 + K3)`, `L = G_Q + G_R` and `P = S_j + G_P,j`.
**Listed instances:** `(k1, k2, K3) = (10, 10, 954)` with `t = 2, 3, …, 19` (§6).

## 1. The scheme

**Index, trilinear form, query and reconstruction** are those of the cube scheme.
- **Index.** The index `i < n0` is `ℓ = k1 + k2 + k3 = ⌈log₂ n0⌉` wires. It splits by wiring as
  `i = c·K1K2 + b·K1 + a`, where `a` is the low `k1` wires, `b` the next `k2` and `c` the top `k3`. Write
  `x_{c,b,a} = x_i`.
- **Query.** The client draws `α ∈ {0,1}^{K1}`, `β ∈ {0,1}^{K2}` and `γ ∈ {0,1}^{K3}` uniformly. It sends
  `q_1 = (α, β, γ)` and `q_2 = (α ⊕ e_a, β ⊕ e_b, γ ⊕ e_c)`.
- **Answer.** Server `j`, holding `q_j = (α', β', γ')`, returns

      F_A[a'] = ⊕_{b,c} β'_b γ'_c x_{c,b,a'},   F_B[b'] = ⊕_{a,c} α'_a γ'_c x_{c,b',a},
      F_C[c'] = ⊕_{a,b} α'_a β'_b x_{c',b,a}.

- **Reconstruction.** The client outputs `F^1_A[a] ⊕ F^2_A[a] ⊕ F^1_B[b] ⊕ F^2_B[b] ⊕ F^1_C[c] ⊕ F^2_C[c]`.

**What is new: how the servers compute the answer.** For a set `T` of `c`-coordinates in one group `g`, and for a
set `T` of `a`-coordinates in one group, define the **subset-sum records**

    Y1_{g,T}[b·K1 + a] = ⊕_{c ∈ T} x_{c,b,a}   (K1K2 bits),
    Y2_{g,T}[c·K2 + b] = ⊕_{a ∈ T} x_{c,b,a}   (K2K3 bits).

`T` is written as the integer whose bit `j` says whether the `j`-th coordinate of the group is in `T`.

**Storage (both servers).** Structure 2 comes first.
- For every group `g` of `a`, every `T < 2^{t_g}` and every `k < m2`, block `base2(g, k) + T` holds bits
  `[k·w, (k+1)·w)` of `Y2_{g,T}`. Here `base2(g, k) = m2·Σ_{g' < g} 2^{t_{g'}} + k·2^{t_g}`.
- Structure 1 follows, starting at block `M2 = m2·Σ2`. For every group `g` of `c`, block `base1(g, k) + T`, with
  `base1(g, k) = M2 + m1·Σ_{g' < g} 2^{t_{g'}} + k·2^{t_g}`, holds bits `[k·w, (k+1)·w)` of `Y1_{g,T}`.
- In the last block of a record part, positions at or beyond the record length are alignment gaps holding constant
  0. They lie before the next block, which starts another record part, except in the final block of the store.
- The stored length ends at the last record bit of the final block, which is part `m1 − 1` of the last record of
  structure 1. That is, `S_j = w·(m1·Σ1 + m2·Σ2) − (w·m1 − K1K2)`. Positions of the final block at or beyond `S_j`
  are not stored, and read as constant zeros (rules §3). So every gap that is stored is followed by a further
  record part, which it keeps block-aligned.
- At the listed points `K1K2 = 2^20 = 32·w`, so `m1 = 32`, structure 1 has no gaps and `S_j = w·(m1·Σ1 + m2·Σ2)`.
  `K2K3 = 976,896 = 29·w + 26,624`, so `m2 = 30`, and each structure-2 record part `k = 29` is followed by 6,144
  gap positions. These are interior, since structure 1 follows structure 2.

**Answer computation.**
1. **Reads.** For every group `g` of `c` and `k < m1`, read the block at constant base `base1(g, k)` whose offset
   is the `γ'` wires of group `g`, in order of significance. That block is part `k` of `Y1_{g, γ'|g}`. For every
   group `g` of `a` and `k < m2`, read the block at base `base2(g, k)` whose offset is the `α'` wires of group `g`.
2. **Combine.** `Y[p] = ⊕_g read1(g, ⌊p/w⌋)[p mod w]` for `p < K1K2`, and `Z[p] = ⊕_g read2(g, ⌊p/w⌋)[p mod w]`
   for `p < K2K3`. These are XOR chains over the groups.
3. **Flip vectors.**
   - `F_B[b] = ⊕_a (α'_a ∧ Y[b·K1 + a])`;
   - `F_A[a] = ⊕_b (β'_b ∧ Y[b·K1 + a])`;
   - `F_C[c] = ⊕_b (β'_b ∧ Z[c·K2 + b])`.

## 2. Correctness

**Lemma 1.** On every execution, `Y[b·K1 + a] = ⊕_c γ'_c x_{c,b,a}` and `Z[c·K2 + b] = ⊕_a α'_a x_{c,b,a}`. So
the answer equals `(F_A, F_B, F_C)` of §1.

*Proof.*
- The read of group `g` and part `k` returns part `k` of `Y1_{g,T}` with `T = γ'|_g`, so its bit at `p` is
  `⊕_{c ∈ g} γ'_c x_{c,b,a}`. XOR-ing over the groups, which partition `[K3]`, gives `⊕_c γ'_c x_{c,b,a}`. The
  same holds for `Z`.
- Then `F_B[b] = ⊕_a α'_a ⊕_c γ'_c x_{c,b,a}` and `F_A[a] = ⊕_b β'_b ⊕_c γ'_c x_{c,b,a}`, which are the
  definitions. Likewise `F_C[c] = ⊕_b β'_b ⊕_a α'_a x_{c,b,a}`. ∎

Given Lemma 1, the reconstruction is that of the cube scheme. The output is
`⊕_{s ∈ {0,1}^3} Φ(α ⊕ s_1 e_a, β ⊕ s_2 e_b, γ ⊕ s_3 e_c)`, the third mixed difference of the trilinear form
`Φ(α, β, γ) = ⊕ α_a β_b γ_c x_{c,b,a}`, and that equals `x_{c,b,a}`:
- server 1's `F^1_A[a] = Φ(α ⊕ e_a, β, γ) ⊕ Φ(α, β, γ)`, and likewise for `B` and `C`;
- server 2's `F^2_A[a] = Φ(α', β', γ') ⊕ Φ(α, β', γ')`;
- the two own-corner values each appear three times, and the six other corners once each.

By trilinearity, the XOR over the eight corners is
`⊕ (α ⊕ α')_{a''}(β ⊕ β')_{b''}(γ ⊕ γ')_{c''} x_{c'',b'',a''} = x_{c,b,a}`. So `ε_c = 0`, `kc = "perfect"`.

## 3. Privacy

Server 1's query `(α, β, γ)` is uniform for every index. Server 2's query is that uniform vector XOR-ed with a fixed
vector, so it is also uniform. The servers use no coins. The read addresses and the answer are fixed functions of
`(DS_j, q_j)`. So each server's view has the same distribution for every two indices: `ε_p = 0`, `kp = "perfect"`.

## 4. Circuits and exact gate counts

### 4.1 Preprocessing and layout: `S_j`, `G_P,j`

**Building the records.** For each group of `c` with `t_g` coordinates, and each position `p`:
- `Y1_{g,0}[p] = 0` is a constant, with no gate;
- `Y1_{g,{j}}[p] = x_{c_j, b, a}` is a wire, with no gate;
- for `|T| ≥ 2`, `Y1_{g,T}[p] = Y1_{g,T∖{max T}}[p] ⊕ x_{c_{max T}, b, a}` is one XOR gate.

That is `(2^{t_g} − t_g − 1)·K1K2` gates per group of `c`, and likewise `(2^{t_g} − t_g − 1)·K2K3` per group of
`a`. So `G_P,j = Π1·K1K2 + Π2·K2K3`. These gates compute pairwise distinct non-zero linear forms of `x`, so none
folds or merges. Each is a stored output. Replacing a store gate by `0`, `1`, one of its inputs or a negation,
or by any other wire, changes that stored bit for some database, because distinct linear forms of size `≥ 2`
differ from each other, from single variables and from constants. The tests of §4.6 scan the built store circuits
exactly as well.

**Storage size.** The layout of §1 has `m1·Σ1 + m2·Σ2` blocks of `w` bits, and the stored length stops after the
last record bit, so `S_j = w·(m1·Σ1 + m2·Σ2) − (w·m1 − K1K2)`. The interior gap positions hold the constant 0,
written as stored bits (no gate). `P = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Reads.**
- There are `G1·m1 + G2·m2` read nodes. Each has a constant base and, as offset, the query wires of one group, an
  unsigned binary number in order of significance with no gates (rules §3).
- Read `(g, k)` of structure 1 addresses `[base1(g, k), base1(g, k) + 2^{t_g})`. These ranges are pairwise
  disjoint over all `(g, k)` of both structures and lie in `[0, ⌈S_j/w⌉)`. So the addresses are in range and pairwise
  distinct on every execution: `B_j = R_j`.
- The positions used are exactly the record positions: `K1K2` per read group of structure 1 and `K2K3` per group of
  structure 2. Each feeds an XOR (`G1, G2 ≥ 2`) or, if a structure has one group, an AND of step 3. Gap positions
  feed nothing. So `U_j = G1·K1K2 + G2·K2K3`.

**Gates.**
1. `Y`: `(G1 − 1)·K1K2` XORs. `Z`: `(G2 − 1)·K2K3` XORs.
2. `F_B`: `K1K2` ANDs and `K2(K1 − 1)` XORs.
3. `F_A`: `K1K2` ANDs and `K1(K2 − 1)` XORs.
4. `F_C`: `K2K3` ANDs and `K3(K2 − 1)` XORs.

No gate has a constant input or two equal inputs, and no two gates share `(function, inputs)`, so nothing folds or
merges. The total is `(G1 + 3)·K1K2 + G2·K2K3 + (K2 − 1)·K3 − K1 − K2`.

### 4.3 Query: `G_Q = Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3`

**Decoder.** For bits `d` (`k` wires) and an admissible `K`, `build_rdecoder(d, K)` returns the literals
`[d = v]` for `v = 0, …, K − 1`:

- For `k = 1` (so `K = 2`) these are the literals `¬d_0` and `d_0`, and no gate is used.
- For `k ≥ 2` it builds the full decoder of the low `lo` bits (`2^{lo}` literals) and the decoder of the high
  `hi` bits for `K_hi` values. For each `v < K` it emits one gate,
  `[low = v mod 2^{lo}] ∧ [high = ⌊v/2^{lo}⌋]`. The literal polarities are absorbed into the gate's truth table
  (`table = 2^{2·p_u + p_v}`), so no NOT gate is ever built.
- The `K` emitted gates compute `K` distinct functions with distinct `(table, inputs)` keys and non-constant,
  non-complementary inputs, so none folds or merges.
- Every literal of the low decoder is used, since `K > 2^{k−1} ≥ 2^{lo}`. Every literal of the high decoder is
  used, since high values `0, …, K_hi − 1` all occur.

Hence the count is `RDec(k, K)`, and `Dec(k)` for `K = 2^k`. All values `v < K` occur when `d = a`, `b` or `c`
ranges over a valid index.

**Query circuit.** Inputs are the `ℓ` index wires and the coins `α, β, γ`. It builds the decoders
`L_A = build_rdecoder(a, K1)`, `L_B = build_rdecoder(b, K2)` and `L_C = build_rdecoder(c, K3)`, which cost
`Dec(k1) + Dec(k2) + RDec(k3, K3)` gates. It outputs `q_1 = (α, β, γ)` by wiring and
`q_2 = (α_t ⊕ L_A[t])_t ‖ (β_t ⊕ L_B[t])_t ‖ (γ_t ⊕ L_C[t])_t`. Each of these is one XOR gate, or one XNOR when
the literal is negative (`k = 1`), for `K1 + K2 + K3` gates in all. These inputs are distinct, so nothing merges.
The client state is the `K1 + K2 + K3` decoder literals; for a coordinate with `k = 1`, the state is the index wire
together with the two polarities. The circuit contains no NOT gate.

### 4.4 Reconstruction: `G_R = 3(K1 + K2 + K3) − 1`

For each coordinate `A`, `B`, `C` with size `K` and state literals `L`:

- `V[t] = F^1[t] ⊕ F^2[t]`: `K` XOR gates.
- `T[t] = L[t] ∧ V[t]`, with the literal polarity absorbed: `K` gates.
- `sel = OR_t T[t]`, as a balanced binary tree of `K − 1` OR gates. Exactly one `L[t]` is 1 (the true coordinate),
  so `sel = V[coordinate]`.

The output is `sel_A ⊕ sel_B ⊕ sel_C`, which takes 2 gates. The total is `3(K1+K2+K3) − 3 + 2`. All gate inputs are
distinct non-constant wires, and no NOT gate occurs. By §2, the output is `x_i`.

### 4.5 No padding (rules §5)

1. **Kind 1 (stored bits).** Every record position is used on some execution.
   - Record `(g, T)` is read whenever the group's query bits equal `T`, which happens for every `T`, because `γ'`
     and `α'` range over all values. Its record positions feed an XOR of step 1 of §4.2, or an AND of step 3 if
     the structure has one group.
   - This includes the empty-subset records `Y_{g,0} = 0`. They hold the empty-subset sum required by
     linearity, `Y_{g,T} ⊕ Y_{g,T'} = Y_{g,T △ T'}`, which Lemma 1 uses: each read must return
     `⊕_{c ∈ g} γ'_c x` for every `γ'`.
   - The only stored positions never used are the interior alignment gaps (§1): 6,144 after each structure-2
     record part `k = 29` at the listed points. Each is followed by a further record part, which starts at the next
     block boundary. They are the unused positions that keep later records within their blocks, which rules §5
     kind 1 exempts ("unused positions that the proof shows keep later records within their blocks"). No gap
     follows the last record: the store ends at its last bit.
   - The aligned layout is needed: the read address `base + T` uses the raw query bits as offset, so every part
     `k` of every record must begin at a block boundary.
2. **Kind 2 (message bits).** This is as in the cube scheme.
   - Query bit `γ'_c` is an address bit of its group's structure-1 reads. Changing it changes `Y[p]`, and hence
     `F_A`, for some database.
   - `α'_a` is an address bit of structure 2 and an AND input of `F_B`.
   - `β'_b` is an AND input of `F_A` and `F_C`.
   - The answer bits are used by the client when the index has the matching coordinate.
   - No message bit equals another on every execution. The query bits are independent coins, or coins XOR-ed with
     distinct minterms. The answer bits are distinct polynomials (below).
3. **Kind 3 (removable gates and reads).** Every read output wire at a record position feeds a gate, so no read is
   removable.

   **Every server wire is a multilinear polynomial over F₂** in the variables `x`, `α'`, `β'` and `γ'`, and every
   assignment of these is a valid execution.
   - A read output at position `p = b·K1 + a` of structure-1 group `g` equals `⊕_{c ∈ g} γ'_c x_{c,b,a}`, because
     the record read is `Y1_{g, γ'|g}`.
   - A structure-2 read output equals `⊕_{a ∈ g} α'_a x_{c,b,a}`.
   - The gates compute:
     - the `Y` chain prefixes `⊕_{c ∈ g_0 ∪ … ∪ g_s} γ'_c x_{c,b,a}` (`s ≥ 1`), and the `Z` prefixes likewise;
     - the ANDs `α'_a Y[b][a] = ⊕_c α'_a γ'_c x_{c,b,a}`, `β'_b Y[b][a]` and `β'_b Z[c][b] = ⊕_a α'_a β'_b x_{c,b,a}`;
     - the prefixes of the chains of `F_A`, `F_B` and `F_C`.

   **Replacement by `0`, `1`, an input or its negation.** For each gate, choose a database supported on at most two
   positions, and query bits, so that the gate's two inputs take each of the four value pairs, and the gate's value
   reaches an output unchanged.
   - **`Y` chain gate `y = s ⊕ t`**, where `s` is the prefix over groups `< g` and `t` the read of group `g` at
     position `(b, a)`.
     - Put a 1 in the database at `(c_1, b, a)` with `c_1` in an earlier group, and/or at `(c_2, b, a)` with `c_2`
       in group `g`, and set `γ'_{c_1} = γ'_{c_2} = 1`. Then `(s, t)` takes any pair of values.
     - With `β' = e_b`, `F_A[a] = Y[b][a]`, and the later groups contribute 0 (no 1s there). So `y` reaches
       `F_A[a]` unchanged.
     - An XOR with independent inputs differs from `0`, `1`, `s`, `¬s`, `t` and `¬t` at suitable pairs.
   - **`Z` chain gate.** The same, with `α'` and output `F_C[c]` under `β' = e_b`.
   - **`α'_a ∧ Y[b][a]`.** `α'_a` is free, and `Y[b][a]` is controlled by a single database 1 at `(c, b, a)` with
     `γ'_c = 1`. With `α' = e_a` on that row, `F_B[b]` equals the gate. An AND with independent inputs differs from
     `0` at `(1,1)`, from `1` at `(0,0)`, from `p` and `¬q` at `(1,0)`, and from `q` and `¬p` at `(0,1)`.
   - **`β'_b ∧ Y[b][a]`** (output `F_A[a]`) and **`β'_b ∧ Z[c][b]`** (output `F_C[c]`): the same.
   - **`F_A`, `F_B`, `F_C` chain gates `y = s ⊕ t`.** Use a database with one 1 in an earlier term's support and
     one in `t`'s support, with the relevant query bits 1. Then `s` and `t` take any pair of values, and `y` is the
     output, since the later terms are 0.

   **No gate equals another wire or its negation.**
   - Every gate's polynomial is non-zero and has no constant term, so it is not constant and not `1 ⊕` another
     such polynomial.
   - Distinct gates carry distinct sets of monomials:
     - the `Y` prefixes `{γ'_c x_{c,b,a}}` over different unions of groups, or different `(b, a)`;
     - the `Z` prefixes `{α'_a x_{c,b,a}}`, likewise;
     - the AND gates have degree-2 monomials in two query variables times `x` (`α'γ'x`, `β'γ'x`, `α'β'x`), with
       distinct index sets;
     - the chain prefixes of `F_A`, `F_B`, `F_C` carry distinct unions of these.
   - The read output wires carry `{γ'_c x : c ∈ g}` for a single group, or `{α'_a x : a ∈ g}`, which no gate
     carries: every `Y` or `Z` prefix gate covers at least two groups. Query input wires carry single degree-1
     monomials.
   - Two different multilinear polynomials differ as functions on the cube.

   **Client circuits.** They are the cube scheme's circuits (§4.3–§4.4). Submission 887b6a14 is cited as context
   only, and the argument is given in full here. Every index `i < n0`, coin string and database is a valid
   execution.
   - *Decoders.* The top-level gate for `v = (v_lo, v_hi)` is `P ∧ Q` with `P = [low = v_lo]` and
     `Q = [high = v_hi]`, and the state literal `[d = v]` is an output of the query circuit. It differs:
     - from `0` at `d = v`;
     - from `1` at any `d ≠ v`;
     - from `¬P` and `¬Q` where they are 0;
     - from `P` at a valid `d` with the same low and a different high part (`K_hi ≥ 3` when `ρ < 2^{lo}`,
       `K_hi ≥ 2` otherwise);
     - from `Q` at a valid `d` with the same high and a different low part (`ρ ≥ 2`).

     Recursion covers the high decoder. These are exactly the admissibility conditions.
   - *Query XORs* `q = α_t ⊕ L_A[t]` (an XNOR with `¬d_0` when `k = 1`; likewise for `B` and `C`). `q` is an
     output, `α_t` is a free coin and `L_A[t] = [a = t]` is controlled by the index, with both values occurring.
     The inputs are independent, and an XOR with independent inputs differs:
     - from `0` and `1` (vary `α_t`);
     - from `α_t` and `¬α_t` (take `L = 1`, resp. `L = 0`);
     - from `L` and `¬L` (take `α_t = 1`, resp. `α_t = 0`).

     The decoder literals feed both `q` and the reconstruction, so the decoder gates are observable at `q`
     already.
   - *Reconstruction.*
     - **Answer bits.** For index `(c, b, a)` and coins `(α, β, γ)`, §2 gives
       `V_A[a] = x_{c,b,a} ⊕ ⊕_{c''} γ_{c''} x_{c'',b,a} ⊕ ⊕_{b''} β_{b''} x_{c,b'',a}`, and symmetrically for
       `V_B[b]` (the `γ` and `α` terms) and `V_C[c]` (the `α` and `β` terms).
     - **With all coins 0,** `F^1 = 0` and `V_A[a'] = x_{c,b,a'}` for every `a'`. So with the database
       `{(c, b, a*)}`, or the empty one, `V_A = e_{a*}`, or `0`.
     - **Reaching the output.** The output is `(sel_A ⊕ sel_B) ⊕ sel_C`, so any change of `sel_A` changes it. The
       selector wires of `A` feed only `sel_A`. Since `L` is one-hot at `a`, `sel_A = T[a] = V[a]`, and every
       other `T[t]` is 0.
     - **AND `T[t] = L[t] ∧ V[t]`.** Take all coins 0.
       - `a = a* = t`: `(L[t], V[t]) = (1, 1)` and `sel_A = 1`, which refutes `0`, `¬L` and `¬V`.
       - `a = t` with the empty database: `(1, 0)`, and replacing by `L` makes `sel_A = 1 ≠ 0`.
       - `a ≠ t = a*`: `(0, 1)` with `T[a] = V[a] = 0`, so `sel_A = 0`. Replacing by `V` or by `¬L` makes it 1.
       - `a ≠ t` with the empty database: replacing by `1` makes `sel_A = 1`.
     - **XOR `V[t] = F^1[t] ⊕ F^2[t]`.** Take an index with `a = t`, coins `α = 0`, `β = e_{b'}` and `γ = e_{c'}`
       with `b' ≠ b` and `c' ≠ c` (`K2, K3 ≥ 2`).
       - Then `F^1_A[t] = x_{c',b',t}` and
         `F^2_A[t] = x_{c,b,t} ⊕ x_{c',b,t} ⊕ x_{c,b',t} ⊕ x_{c',b',t}`.
       - The databases `{}`, `{(c', b', t)}`, `{(c, b', t)}` and `{(c', b', t), (c, b', t)}` give
         `(F^1[t], F^2[t]) = (0, 0), (1, 1), (0, 1), (1, 0)`.
       - Since `sel_A = V[t]`, this refutes `0`, `1` and each input or negated input.
     - **OR node `o = s ∨ u`** of the tree, where `s` and `u` are ORs over disjoint index sets `I_s` and `I_u`.
       Take all coins 0.
       - With `a ∈ I_s` and the database `{(c, b, a)}`, `(s, u) = (1, 0)` and `o = sel_A`. This refutes `0`, `u`
         and `¬s`.
       - With `a ∈ I_u`, `(0, 1)` refutes `s` and `¬u`.
       - With the empty database, `(0, 0)` refutes `1`.
     - **Final XORs** `X1 = sel_A ⊕ sel_B` and `X2 = X1 ⊕ sel_C`. `X2` is the output, and `X1` feeds only `X2`.
       - With `α = γ = 0` and `β = e_{b'}` (`b' ≠ b`): `sel_A = x_{c,b,a} ⊕ x_{c,b',a}` and `sel_B = x_{c,b,a}`.
         These take all four value pairs over the databases on `{(c,b,a), (c,b',a)}`.
       - With `β = γ = 0` and `α = e_{a'}` (`a' ≠ a`): `X1 = x_{c,b,a'}` and `sel_C = x_{c,b,a} ⊕ x_{c,b,a'}`, all
         four pairs.

       So each XOR differs from `0`, `1` and every input or negated input on a valid execution.
     - **Distinctness** (no gate equals another non-descendant wire or its negation) is certified mechanically
       below.

   Mechanically, `listed_point_client_certificate` builds the actual 6,290-gate query circuit and 9,005-gate
   reconstruction circuit at `(10, 10, 954)`. On 36,864 valid executions (3,072 indices covering every value of
   `a`, `b` and `c`; coin strings `0` and `1^{3002}`; six structured databases per index) it refutes every
   replacement in `{0, 1, a, ¬a, b, ¬b}` of every gate. It also separates every gate's value column from every other
   non-descendant wire and its negation. Every small-case test applies the same strict scan to the built query,
   reconstruction, answer and store circuits (§4.6).
4. **Kind 4 (static duplicate reads).** The read address ranges are pairwise disjoint (§4.2).
5. **Kind 5.** The errors are zero.

### 4.6 Cost script and small-case test

`costs.py` builds every circuit gate by gate, using a folding/merging builder with the semantics of
`checkers/reference_circuits.py`. It folds constants, equal inputs and one-argument tables, and merges identical
gates. It does not fold `f(u, ¬u)`, but no NOT node is ever built, which the scans assert. All builders take the block width `w` as a parameter. The theorem uses
`w = 32768`, and the tests use the same code at small `w`. `small_case_test()` checks:
1. **Client decoders.** For every admissible `(k, K)` with `k ≤ 8` (80 cases) the decoder is checked on every
   value: minterms, count `RDec`, and the exact scan.
2. **Exhaustive client protocol at `(1, 1, 2)`.** It covers every index, coin string and database (131,072
   executions), through the built query and reconstruction circuits with direct answers, followed by the exact scan.
3. **Witness-certified client protocol** at `(1,1,4)`, `(1,2,8)`, `(2,2,14)`, `(3,3,15)`, `(2,3,26)`, `(3,2,30)`
   and `(2,2,2)`: 92,640 executions, with the scan.
4. **Client closed forms.** `G_Q` and `G_R` equal the built counts on 144 triples.
5. **Precomputed answer, exhaustive** at `(k1, k2, K3, t, w) = (1, 1, 2, 2, 2)`. On every query and every database
   (16,384 executions), the test:
   - preprocesses with the built store circuit, checking the count `G_P` and the length `S`;
   - reads at the stated addresses, which are checked to be in range and pairwise distinct;
   - evaluates the built answer circuit, checking the count `G_A` and the read count `R`;
   - compares with the direct trilinear answer;
   - runs the exact scan of the answer circuit and of the store circuit over all these executions.
6. **Precomputed answer, linearity-exhaustive** at `(1,1,3,2,2)`, `(2,1,3,2,4)`, `(2,1,5,2,4)`, `(1,1,5,3,2)`,
   `(2,2,3,2,4)`, `(1,1,5,2,8)` and `(2,1,3,3,16)`. These have `G1 ≥ 2` or `G2 ≥ 2` (multi-group XOR chains),
   partial last groups, interior alignment gaps and a truncated final block (`S_j < w·blocks`).
   - For a fixed query, the stored records, the read outputs and the answer are linear functions of `x` over F₂:
     every read returns stored bits that are linear forms of `x`, and every answer gate is an XOR of such wires or
     an AND with a query bit.
   - So checking every query against the zero database and against each of the `n0` unit databases certifies the
     answer on every database.
   - This runs on 233,088 executions in total, with the same checks and the exact scans of the answer and store
     circuits over them.
7. **Precomputed answer, sampled** at 10 more tuples: `(1,1,3,2,2)`, `(1,2,3,2,4)`, `(2,1,5,2,4)`, `(2,2,5,2,8)`,
   `(2,2,7,3,8)`, `(2,2,6,4,4)`, `(3,2,5,3,8)`, `(2,3,9,2,16)`, `(1,1,5,3,2)` and `(2,2,4,3,32)`. These include
   partial last groups, alignment gaps and single-group structures. The tuples run on
   `2 + 160 + n0 + 2·(K1 + K2 + K3)` structured and random executions each, 2,772 in all, with the same checks and
   scans.
8. **Precomputed closed forms.** `S`, `R`, `G_A` and `G_P` equal the built circuits' values on 180 more tuples.

`listed_point_client_certificate()` is described in §4.5. The answer and store circuits at the listed points
(between `10^8` and `10^14` gates) are not built. Their counts at the listed points are the closed forms proved for
all parameters in §4.1–§4.2, and the tests confirm them on the small instances.

## 5. The cost theorem

Collecting §4, both servers have the quantities of §0, with `G_Q` and `G_R` as in the cube scheme. Correctness and
privacy are perfect.

## 6. Native points

`(k1, k2, K3) = (10, 10, 954)`, so `K1 = K2 = 1024`, `K3 = 954` and `n0 = 1,000,341,504 ≥ 10^9`. Each point is
padded (rules §5.1), with no conversion overhead. The admissibility of `(10, 954)` is as in the cube scheme:
- `lo = hi = 5`, `K_hi = 30`, `ρ = 26`;
- `(5, 30)`: `K_hi = 4`, `ρ = 6`;
- `(2, 4)` is a power of two.

For every listed point:
- `m1 = 32` and `m2 = 30`;
- `C_q,j = C_a,j = 3,002`, so `C = 6,004`;
- `G_Q = 6,290` and `G_R = 9,005`, so `L = 15,295`;
- `U_j = G1·2^20 + G2·976,896`.

The groups have size `t`, except the last group of `c` (`954 mod t`) and of `a` (`1024 mod t`) when non-zero.

| id | `t` | groups (c; a) | `R_j = B_j` | `S` | `G_A` | `G_P` | `W` | `P` |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| `pcube_1024_1024_954_t2` | 2 | 477×2, 512×2 | 30,624 | 4,013,948,928 | 1,004,461,126 | 1,000,341,504 | 2,007,948,358 | 5,014,290,432 |
| `pcube_1024_1024_954_t3` | 3 | 318×3, 341×3 (+ last -/1) | 20,436 | 5,351,276,544 | 671,665,222 | 2,666,274,816 | 1,341,312,070 | 8,017,551,360 |
| `pcube_1024_1024_954_t4` | 4 | 238×4, 256×4 (+ last 2/-) | 15,328 | 8,023,703,552 | 504,814,662 | 5,497,159,680 | 1,007,082,566 | 13,520,863,232 |
| `pcube_1024_1024_954_t5` | 5 | 190×5, 204×5 (+ last 4/4) | 12,262 | 12,825,133,056 | 404,661,318 | 10,383,702,016 | 806,462,534 | 23,208,835,072 |
| `pcube_1024_1024_954_t6` | 6 | 159×6, 170×6 (+ last -/4) | 10,218 | 21,381,513,216 | 337,892,422 | 18,980,112,384 | 672,715,846 | 40,361,625,600 |
| `pcube_1024_1024_954_t7` | 7 | 136×7, 146×7 (+ last 2/2) | 8,794 | 36,632,788,992 | 291,378,246 | 34,230,003,712 | 579,540,038 | 70,862,792,704 |
| `pcube_1024_1024_954_t8` | 8 | 119×8, 128×8 (+ last 2/-) | 7,680 | 64,160,268,288 | 254,991,430 | 61,707,386,880 | 506,649,670 | 125,867,655,168 |
| `pcube_1024_1024_954_t9` | 9 | 106×9, 113×9 (+ last -/7) | 6,812 | 113,908,908,032 | 226,634,822 | 111,329,456,128 | 449,850,438 | 225,238,364,160 |
| `pcube_1024_1024_954_t10` | 10 | 95×10, 102×10 (+ last 4/4) | 6,162 | 204,714,541,056 | 205,403,206 | 201,870,747,648 | 407,319,622 | 406,585,288,704 |
| `pcube_1024_1024_954_t11` | 11 | 86×11, 93×11 (+ last 8/1) | 5,604 | 372,187,725,824 | 187,173,958 | 368,833,765,376 | 370,805,830 | 741,021,491,200 |
| `pcube_1024_1024_954_t12` | 12 | 79×12, 85×12 (+ last 6/4) | 5,140 | 681,640,460,288 | 172,018,758 | 677,332,684,800 | 340,446,278 | 1,358,973,145,088 |
| `pcube_1024_1024_954_t13` | 13 | 73×13, 78×13 (+ last 5/10) | 4,738 | 1,256,244,379,648 | 158,889,030 | 1,250,156,767,232 | 314,143,814 | 2,506,401,146,880 |
| `pcube_1024_1024_954_t14` | 14 | 68×14, 73×14 (+ last 2/2) | 4,428 | 2,343,986,528,256 | 148,761,670 | 2,334,492,758,016 | 293,858,374 | 4,678,479,286,272 |
| `pcube_1024_1024_954_t15` | 15 | 63×15, 68×15 (+ last 9/4) | 4,118 | 4,355,649,437,696 | 138,634,310 | 4,339,823,933,440 | 273,572,934 | 8,695,473,371,136 |
| `pcube_1024_1024_954_t16` | 16 | 59×16, 64×16 (+ last 10/-) | 3,840 | 8,178,691,473,408 | 129,555,526 | 8,150,795,550,720 | 255,384,646 | 16,329,487,024,128 |
| `pcube_1024_1024_954_t17` | 17 | 56×17, 60×17 (+ last 2/4) | 3,654 | 15,427,542,450,176 | 123,479,110 | 15,377,103,927,296 | 243,213,382 | 30,804,646,377,472 |
| `pcube_1024_1024_954_t18` | 18 | 53×18, 56×18 (+ last -/16) | 3,406 | 29,064,043,692,032 | 115,377,222 | 28,971,334,785,024 | 226,985,030 | 58,035,378,477,056 |
| `pcube_1024_1024_954_t19` | 19 | 50×19, 53×19 (+ last 4/17) | 3,252 | 54,932,648,493,056 | 110,349,382 | 54,759,011,323,904 | 216,910,918 | 109,691,659,816,960 |

**Headline point** (the declared `depir_point` check): `pcube_1024_1024_954_t2`, with `G1 = 477`, `G2 = 512`,
`R_j = 477·32 + 512·30 = 30,624`, `S = 32768·(32·477·4 + 30·512·4) = 4,013,948,928`,
`G_A = 480·2^20 + 512·976,896 + 1023·954 − 2048 = 1,004,461,126`, `G_P = 477·1·2^20 + 512·1·976,896 = 1,000,341,504`,
and

| W | S | C | L | P |
|---|---|---|---|---|
| 32768·30,624 + 1,004,461,126 = 2,007,948,358 | 4,013,948,928 | 6,004 | 15,295 | 5,014,290,432 |

All 18 points satisfy `5·10^8 ≤ S ≤ 10^14` (rules §4.3); the largest is `S = 54,932,648,493,056` at `t = 19`.

## 7. Relation to published work

- **The cube scheme.** The two-server dimension-3 cube scheme of Chor, Goldreich, Kushilevitz and Sudan
  (*Private Information Retrieval*, FOCS 1995 / J. ACM 1998), with the exact client of submission 887b6a14
  (unchanged).
- **The preprocessing.** That of Beimel, Ishai and Malkin (*Reducing the Servers' Computation in Private
  Information Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004): the servers store the XOR of
  every subset of every group of `t` coordinates. This replaces `t` AND/XOR steps per bit by one read.
- **What is new here.**
  - The combination in exact block-level form. A subset-sum record of a group of `c`-coordinates is laid out as
    whole blocks addressed by the raw `γ'` bits, and one read returns, for every `(b, a)`, the partial fold
    `⊕_{c∈g} γ'_c x_{c,b,a}` of the cube's shared intermediate `Q[b][a]`. That intermediate feeds both `F_A` and
    `F_B`.
  - A second structure over `a`-groups gives `F_C`.
  - The result is a family of 18 points with the cube scheme's communication (6,004 bits) and client work
    (15,295 gates), and `W` from 2,007,948,358 (`t = 2`, `S = 4,013,948,928`) down to 216,910,918
    (`t = 19`, `S = 54,932,648,493,056`). The cube itself has `W = 5,005,898,822`.

No asymptotic claims are made. All counts are exact (closed forms and the recursion `RDec`).
