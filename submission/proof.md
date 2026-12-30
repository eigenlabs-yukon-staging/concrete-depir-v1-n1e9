# The cube scheme with precomputed subset sums and a shared zero block (computed read addresses): C = 6,004, L = 15,295

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no upper bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the 3 native points (§6).

Notation:
- `w = 32768`, and bits are XOR-ed over F₂.
- `e_t` is the unit vector with a single 1 at position `t`.
- A *literal* is a wire `u` or its negation; `(u, 1)` means `u` and `(u, 0)` means `¬u`.
- A gate is any two-input Boolean function and costs 1. Wires, fan-out and constants are free (rules §3).
- Every "chain" or "tree" of `s` terms below uses exactly `s − 1` two-input gates.

## 0. The theorem

**Parameters and range.** Integers `k1 ≥ 1`, `k2 ≥ 1`, `K3 ≥ 2` and `t ≥ 1`, with `K1·K2 ≥ w` (that is, `k1 + k2 ≥ 15`).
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
- Write `Σ1 = Σ_{groups g of c} (2^{t_g} − 1)` and `Σ2 = Σ_{groups g of a} (2^{t_g} − 1)`, and
  `Π1 = Σ_g (2^{t_g} − t_g − 1)` and `Π2` likewise, where `t_g` is the size of group `g`.
- Since `K1K2 ≥ w` and both are powers of two, `m1 = K1K2/w` exactly.
- **Run starts.** The record runs are numbered from block 1 in the order of §1: first `(structure 2, g, k)` for the
  groups `g` of `a` and `k < m2`, then `(structure 1, g, k)` for the groups of `c` and `k < m1`. A run of a group
  of size `t_g` has `2^{t_g} − 1` blocks. Each run starts at block `s = 1 + Σ (2^{t_{g'}} − 1)`, the sum taken
  over all earlier runs.
- **Address constants of a run** of size `t_g ≥ 2` starting at `s`: write `s − 1 = 2^{t_g}·α_s + β_s` with
  `0 ≤ β_s < 2^{t_g}`, put `h0 = α_s + [β_s > 0]`, `κ = bitlength(h0)`, `h = 2^κ + h0`, and
  `v = 2^{t_g}·h − (s − 1)`. Then `v = 2^{t_g + κ} + v_lo`, with `v_lo = (2^{t_g} − β_s) mod 2^{t_g}`.
- **Address gates of a group** `g` of size `t_g ≥ 2`: `A_g = |J_g| + (t_g − 1)·[J_g ≠ ∅ or some run of g has h0 ≠ 0]`,
  where `J_g` is the set of bit positions `j < t_g` with `bit_j(v_lo) = 1` for some run of `g`. `A_g = 0` if
  `t_g = 1`. `A = Σ_g A_g` over the groups of both structures (`costs.pz_addr_total`). The condition "some run
  has `h0 ≠ 0`" holds exactly when the group has a run starting at a block `s ≥ 2`. `A` is a procedure-defined
  count: `group_addr_count` evaluates this formula, and the tests compare it with the circuits built by
  `build_addr_run` (§4.6).

**Theorem.** For every parameter tuple in this range there is a two-server PIR scheme for `n0`-bit databases with
**perfect correctness** (`ε_c = 0`) and **perfect privacy** (`ε_p = 0`). Both servers are identical, and their
circuits have exactly

| Quantity | Value (each server `j = 1, 2`) |
|---|---|
| `S_j` | `w·(1 + m1·Σ1 + m2·Σ2)` |
| `R_j = B_j` | `G1·m1 + G2·m2` (`B_j` as the worst case, attained when every group's query bits are non-zero) |
| `U_j` | `G1·K1K2 + G2·K2K3` (worst case, attained in the same executions) |
| `G_A,j` | `(G1 + 3)·K1K2 + G2·K2K3 + (K2 − 1)·K3 − K1 − K2 + A` |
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
**Listed instances:** `(k1, k2, K3) = (10, 10, 954)` with `t = 1, 2, 3` (§6).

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

**Storage (both servers).** Block 0 is the **zero block** `0^w`. The record runs follow from block 1.
- Structure 2 comes first. For every group `g` of `a` and every `k < m2` there is a run of `2^{t_g} − 1` blocks
  starting at block `s2(g, k)`. Block `s2(g, k) + T − 1` (`1 ≤ T < 2^{t_g}`) holds bits `[k·w, (k+1)·w)` of
  `Y2_{g,T}`.
- Structure 1 follows. For every group `g` of `c` and `k < m1`, block `s1(g, k) + T − 1` holds bits
  `[k·w, (k+1)·w)` of `Y1_{g,T}`.
- The runs are consecutive, in the order `(structure 2, g, k)`, then `(structure 1, g, k)`. These are the run
  starts `s` of §0.
- **No empty-subset records are stored.** All groups share the zero block in place of every `Y_{g,0} = 0`. A
  read is redirected to it when the group's query bits are 0.
- In the last block of a structure-2 record part, positions at or beyond the record length `K2K3` are alignment gaps
  holding constant 0. Each is followed by another record part, since structure 1 comes after structure 2.
  Structure 1 has no gaps (`w | K1K2`). The store ends at the last bit of the final structure-1 block:
  `S_j = w·(1 + m1·Σ1 + m2·Σ2)`.
- At the listed points `m1 = 32` and `m2 = 30`. `K2K3 = 976,896 = 29·w + 26,624`, so each structure-2 record part
  `k = 29` is followed by 6,144 interior gap positions.

**Answer computation.**
1. **Reads.** For every group `g` of `c` and `k < m1`, with `T = γ'|_g`, read the block at address
   `addr(s, T) = 0` if `T = 0`, and `s + T − 1` if `T ≠ 0`, where `s = s1(g, k)`. That block is part `k` of
   `Y1_{g,T}`, or the zero block. For every group `g` of `a` and `k < m2`, read likewise with `T = α'|_g` and
   `s = s2(g, k)`. The address is a constant base plus an offset computed by the address subcircuit of §4.2.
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
- The read of group `g` and part `k` returns part `k` of `Y1_{g,T}` with `T = γ'|_g`, or the zero block when
  `T = 0`, which equals part `k` of `Y1_{g,0}`. So its bit at `p` is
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

**Building the records.** The zero block is `w` stored constants, with no gate. For each group of `c` with `t_g`
coordinates, and each position `p`:
- `Y1_{g,{j}}[p] = x_{c_j, b, a}` is a wire, with no gate;
- for `|T| ≥ 2`, `Y1_{g,T}[p] = Y1_{g,T∖{max T}}[p] ⊕ x_{c_{max T}, b, a}` is one XOR gate.

That is `(2^{t_g} − t_g − 1)·K1K2` gates per group of `c`, and likewise `(2^{t_g} − t_g − 1)·K2K3` per group of
`a`. So `G_P,j = Π1·K1K2 + Π2·K2K3`. These gates compute pairwise distinct linear forms of `x` on at least two
variables, so none folds or merges. Each is a stored output. Replacing a store gate by `0`, `1`, one of its inputs
or a negation, or by any other wire, changes that stored bit for some database, because distinct linear forms of
size `≥ 2` differ from each other, from single variables and from constants. The tests of §4.6 scan the built store
circuits exactly as well.

**Storage size.** The layout of §1 has `1 + m1·Σ1 + m2·Σ2` blocks of `w` bits, all of them full except for the
interior gap positions of structure 2. These hold the constant 0, written as stored bits (no gate). So
`S_j = w·(1 + m1·Σ1 + m2·Σ2)` and `P = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

**Address subcircuit of a run** (`costs.build_addr_run`). Let the run start at block `s` and belong to a group of
size `t_g` with query wires `T_0, …, T_{t_g − 1}` (bit `j` of `T`).
- **`t_g = 1`.** The base is 0. The offset is the wire `T_0` at every bit position `j` with `bit_j(s) = 1`, and the
  constant 0 elsewhere. So the address is `s = s + 1 − 1` if `T_0 = 1`, and 0 if `T_0 = 0`. There are no gates.
- **`t_g ≥ 2`.** The base is the constant `s − 1 − 2^{t_g}·h`, which is negative. The offset is
  `off = 2^{t_g}·h + T` if `T ≠ 0`, and `off = v` if `T = 0`, so the address is `s − 1 + T`, resp. 0 (with `h`
  and `v` from §0). With `nz = T_0 ∨ … ∨ T_{t_g−1}` (a chain of `t_g − 1` OR gates), bit `j` of `off` is:
  - `j < t_g`: `bit_j(2^{t_g}h + T) = T_j` and `bit_j(v) = bit_j(v_lo)`. If `bit_j(v_lo) = 0` it is the wire `T_j`.
    If `bit_j(v_lo) = 1` it is the gate `d_j = T_j ∨ ¬nz`, a single two-input gate (truth table `1101`), which is
    `T_j` when `T ≠ 0` and 1 when `T = 0`;
  - `j ≥ t_g`: the constants `bit_{j−t_g}(h)` and `bit_j(v) = [j = t_g + κ]`. Since `h = 2^κ + h0` with
    `h0 < 2^κ`, the pattern `(0, 1)` never occurs. Equal bits give that constant. The pattern `(1, 0)`, at the
    1-bits of `h0`, gives the wire `nz`.
- The offset width is the bit length of `2^{t_g}h + 2^{t_g} − 1`.

**Address gates.** All runs of one group are built on the same wires. The builder merges identical gates, so
the chain for `nz` and each `d_j` exist once per group. `nz` is built only if it is used: either some
`d_j` (`J_g ≠ ∅`) or some run with `h0 ≠ 0`. So the group has exactly `A_g` gates (§0).
- **No folding or merging.** The gates of one group are distinct functions of `T`: the prefixes of the OR chain,
  and the `d_j` for distinct `j`. None equals an input wire: `d_j` is 1 at `T = 0`, and each OR is on at least two
  inputs. No gate has a constant input or two equal inputs. Groups have disjoint inputs. No NOT node is built.
- **Legality (rules §3).** The offset of each read is a vector of wires: query wires, constant wires, `nz`, or
  `d_j` (fan-out and constants are free). On every execution it holds the unsigned binary value stated above with
  no further decoding. The address is `base + off ∈ [0, ⌈S_j/w⌉)`: it is 0 or a block of the read's own run.

**Reads.**
- There are `G1·m1 + G2·m2` read nodes. Read `(g, k)` addresses either block 0 or a block of the range
  `[s, s + 2^{t_g} − 2]` of its own run. The runs' ranges are pairwise disjoint and lie in `[1, ⌈S_j/w⌉)`.
- So two reads address the same block only when both groups' query bits are 0, where both address the zero
  block. That happens on some executions and not on others: an adaptive coincidence (rules §5 kind 4).
- When every group's query bits are non-zero (for example `q_1 = 1`), the `R_j` addresses are pairwise distinct, so
  `B_j = R_j` as the worst case.
- The positions used are the record positions of the part read: `K1K2` per group of structure 1 and `K2K3` per
  group of structure 2, over the `k < m`. Each feeds an XOR (`G1, G2 ≥ 2`) or, if a structure has one group, an AND
  of step 3. Gap positions feed nothing.
- So the positions used number at most `Σ_reads (part length) = G1·K1K2 + G2·K2K3`, with equality when all
  addresses are distinct. That is `U_j` as the worst case.

**Gates.**
0. Address subcircuits: `A` gates.
1. `Y`: `(G1 − 1)·K1K2` XORs. `Z`: `(G2 − 1)·K2K3` XORs.
2. `F_B`: `K1K2` ANDs and `K2(K1 − 1)` XORs.
3. `F_A`: `K1K2` ANDs and `K1(K2 − 1)` XORs.
4. `F_C`: `K2K3` ANDs and `K3(K2 − 1)` XORs.

Outside the address subcircuits, no gate has a constant input or two equal inputs, and no two gates share
`(function, inputs)`, so nothing folds or merges. The total is
`(G1 + 3)·K1K2 + G2·K2K3 + (K2 − 1)·K3 − K1 − K2 + A`.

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
   - The block of record `(g, T)`, `T ≠ 0`, is read whenever the group's query bits equal `T`. This happens for
     every `T`, because `γ'` and `α'` range over all values. Its record positions feed an XOR of step 1 of §4.2, or
     an AND of step 3 if the structure has one group.
   - The zero block is read by a structure-1 read whenever its group's `γ'` bits are 0. All `w` of its positions
     then feed gates, since structure-1 parts are full (`w | K1K2`). It is the single copy of the empty-subset sum
     required by linearity, `Y_{g,T} ⊕ Y_{g,T'} = Y_{g,T △ T'}`, which Lemma 1 uses.
   - The only stored positions never used are the interior alignment gaps of structure 2 (§1): 6,144 after each
     record part `k = 29` at the listed points. Each is followed by a further record part, which starts at the next
     block boundary. These are the unused positions that keep later records within their blocks, which rules §5
     kind 1 exempts. No gap follows the last record: the store ends at its last bit.
2. **Kind 2 (message bits).** This is as in the cube scheme.
   - Query bit `γ'_c` is an input of its group's structure-1 address subcircuits. Changing it changes `T`, and
     `addr(s, ·)` is injective, so the block read changes. By Lemma B below, the answer changes for some database.
   - `α'_a` is an address bit of structure 2 and an AND input of `F_B`.
   - `β'_b` is an AND input of `F_A` and `F_C`.
   - The answer bits are used by the client when the index has the matching coordinate.
   - No message bit equals another on every execution. The query bits are independent coins, or coins XOR-ed with
     distinct minterms. The answer bits are distinct polynomials (below).
3. **Kind 3 (removable gates and reads).**

   **Reads.** Rules §5 kind 3 names as removable the reads whose output wires feed no gate, read address or
   output. Every read here has its record-position output wires feeding gates.
   - Moreover, as a polynomial (below), the output at position `p = b·K1 + a` of a structure-1 read of group `g` is
     `⊕_{c∈g} γ'_c x_{c,b,a}`. Structure 2 is analogous. These are non-zero and pairwise distinct across groups,
     parts and positions, and they differ from every gate, every input wire, the constants, and their negations
     (below). So no existing wire carries a read output's value.
   - Each read output reaches an output. With `β' = e_b`, `γ'` equal to 1 at one `c ∈ g` and 0 elsewhere, and the
     database `{(c, b, a)}`, the read output is 1, every other read output at `p` is 0, and `F_A[a] = Y[p] = 1`.
     With the empty database it is 0. Structure 2 is the same, with `F_C[c]`.
   - Gap positions feed nothing. No read is removable.

   **Lemma B (a change of block is observed).** Any two distinct blocks of `DS_j` hold different vectors of linear
   forms of `x`. Suppose that on some execution some reads of one group `g` (any non-empty subset of its parts `k`)
   fetch wrong blocks: read `(g, k)` fetches `Y_k` instead of its correct block `X_k ≠ Y_k`. Suppose also that the
   reads of all other groups are unchanged. Then for a suitable choice of the query bits outside the group and of
   the database, the answer changes.
   - *Distinct contents.* Every record part has record positions 0 and 1, since its length is `w` or the even
     `K2K3 − (m2 − 1)w`. At positions `(0, 1)`:
     - part `k` of `Y1_{g,T}` holds `(⊕_{c∈T} x_{c,b,a}, ⊕_{c∈T} x_{c,b,a+1})`, where `(b, a)` are the coordinates
       of `p = k·w`, and `a` is even;
     - part `k` of `Y2_{g,T}` holds `(⊕_{a∈T} x_{c,b,a}, ⊕_{a∈T} x_{c,b+1,a})`, where `(c, b)` are the coordinates
       of `k·w`, and `b` is even;
     - the zero block holds `(0, 0)`.

     Within a structure, different `k` give disjoint variables, and different `(g, T)` give different coordinate
     sets. Across the structures, the position-0 forms agree only if both are the same single variable
     `x_{c,b,a}`, and then the position-1 forms are `x_{c,b,a+1} ≠ x_{c,b+1,a}`. Every record form is non-zero.
   - *Observation.* Fix one changed part `k`, with `X = X_k` and `Y = Y_k`. Let `r ∈ {0, 1}` be a position where
     `X` and `Y` differ. One exists by *Distinct contents*, and both are record positions of `X`'s part. Let
     `δ = X[r] ⊕ Y[r]`, a non-zero linear form. For structure 1, `p = k·w + r = b·K1 + a`. Set `α' = e_a` (the `α'` bits are not inputs of structure-1
     addresses). Then `F_B[b] = ⊕_{a'} α'_{a'} Y[b·K1 + a'] = Y[p]`, which changes by `δ`. For structure 2,
     `p = c·K2 + b`, and with `β' = e_b`, `F_C[c] = Z[p]` changes by `δ`. A database with `δ(x) = 1` shows the
     change. Other positions of the same and other changed parts do not enter these output bits.

   **Address gates.** An address gate of group `g` affects the answer only through the addresses of the reads of
   group `g`. By Lemma B it is enough that each replacement by `0`, `1`, an input or a negated input changes the
   offset of some read of the group for some `T`. A replacement whose address leaves `[0, ⌈S_j/w⌉)` on some
   execution violates rules §3 ("every address must lie in `[0, ⌈S_j/w⌉)` on every execution"), so it is not an
   admissible removal under kind 3. In-range changes are covered by Lemma B. It is also enough that no address
   gate equals another non-descendant wire, or its negation, as a function of `T`. The group's query bits take
   every value. Every other wire is a query input of another position, a constant, or depends non-trivially on
   some variable outside `T` (a database bit or another query bit). So it differs from every function of `T`
   alone. Write `p_k = T_0 ∨ … ∨ T_k`
   (`1 ≤ k ≤ t_g − 1`, `p_{t_g−1} = nz`). The 1-sets are `{T_i = 1}` for `T_i`, `{T : T_0 … T_k not all 0}` for
   `p_k`, and `{0} ∪ {T_j = 1}` for `d_j`.
   - **Replacements of `d_j`** (inputs `T_j`, `nz`). `d_j` is offset bit `j` of a run with `bit_j(v_lo) = 1`:
     - by `0`, `T_j` or `nz`: differs at `T = 0`;
     - by `1`: at `T = e_{j'}`, `j' ≠ j`;
     - by `¬T_j` or `¬nz`: at `T = e_j`.
   - **Replacements of `p_k`.** Any replacement `f` is a function of `T_0 … T_k`, and `p_k`, the OR of two
     non-constant functions of disjoint variables, equals none of the six. At a `T` with `f(T) ≠ p_k(T)` and
     `T_{k+1} = … = T_{t_g−1} = 0`, `nz` changes value.
     - `nz` exists only if some `d_j` exists or some run of the group has `h0 ≠ 0`. A `d_j` exists only for a run
       with `β_s > 0`, whose `h0 ≥ 1`. So the group has a run with `h0 ≠ 0`.
     - For that run the offset is `2^{t_g}h + T` when `nz = 1`, and `(T ∨ v_lo) + 2^{t_g + κ}` when `nz = 0`
       (bitwise OR in the low part). The parts above bit `t_g` are `h` and `2^κ`, which differ since `h0 ≠ 0`. So
       the offset changes.
   - **Distinctness.** Each pair is separated on some `T` of Hamming weight at most 2:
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
   - `costs.pz_addr_group_test` checks all of this mechanically. For every group of every listed point and of
     `PZ_ADDR_CASES` (§4.6), it builds the group's subcircuit with all its runs, checks every address on every
     `T` and the count `A_g`, and runs the exact single-gate scan with the offset bits as outputs.

   **Every server wire is a multilinear polynomial over F₂** in the variables `x`, `α'`, `β'` and `γ'`, and every
   assignment of these is a valid execution.
   - A read output at position `p = b·K1 + a` of structure-1 group `g` equals `⊕_{c ∈ g} γ'_c x_{c,b,a}`, because
     the block read is part of `Y1_{g, γ'|g}`, or the zero block when `γ'|g = 0`.
   - A structure-2 read output equals `⊕_{a ∈ g} α'_a x_{c,b,a}`.
   - The gates compute:
     - the `Y` chain prefixes `⊕_{c ∈ g_0 ∪ … ∪ g_s} γ'_c x_{c,b,a}` (`s ≥ 1`), and the `Z` prefixes likewise;
     - the ANDs `α'_a Y[b][a] = ⊕_c α'_a γ'_c x_{c,b,a}`, `β'_b Y[b][a]` and `β'_b Z[c][b] = ⊕_a α'_a β'_b x_{c,b,a}`;
     - the prefixes of the chains of `F_A`, `F_B` and `F_C`.

   **Replacement by `0`, `1`, an input or its negation.** For each gate outside the address subcircuits, choose a database supported on at most two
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
   - The address gates are functions of one group's query bits only, and are handled above. Every other gate
     depends on `x`, and so differs from every address gate, query wire and constant, and their negations.
   - Every non-address gate's polynomial is non-zero and has no constant term, so it is not constant and not `1 ⊕` another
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
4. **Kind 4 (static duplicate reads).** Two reads address the same block only when both address the zero block,
   on executions where both groups' query bits are 0. On other executions, for example when both are non-zero, they
   differ. These coincidences are adaptive, which rules §5 kind 4 excludes from padding (§4.2).
5. **Kind 5.** The errors are zero.

### 4.6 Cost script and small-case test

`costs.py` builds every circuit gate by gate, using a folding/merging builder with the semantics of
`checkers/reference_circuits.py`. It folds constants, equal inputs and one-argument tables, and merges identical
gates. It does not fold `f(u, ¬u)`, but no NOT node is ever built, which the scans assert. All builders take
the block width `w` as a parameter. The theorem uses `w = 32768`, and the tests use the same code at small `w`. `small_case_test()` checks:
1. **Client decoders.** For every admissible `(k, K)` with `k ≤ 8` (80 cases) the decoder is checked on every
   value: minterms, count `RDec`, and the exact scan.
2. **Exhaustive client protocol at `(1, 1, 2)`.** It covers every index, coin string and database (131,072
   executions), through the built query and reconstruction circuits with direct answers, followed by the exact scan.
3. **Witness-certified client protocol** at `(1,1,4)`, `(1,2,8)`, `(2,2,14)`, `(3,3,15)`, `(2,3,26)`, `(3,2,30)`
   and `(2,2,2)`: 92,640 executions, with the scan.
4. **Client closed forms.** `G_Q` and `G_R` equal the built counts on 144 triples.
5. **Precomputed answer, exhaustive** at `(k1, k2, K3, t, w) = (1, 1, 2, 2, 2)` and `(1, 1, 2, 1, 2)`. On every
   query and every database (32,768 executions), the test:
   - preprocesses with the built store circuit, checking the count `G_P` and the length `S`;
   - evaluates every read's address subcircuit inside the built answer circuit on every value of its group's
     bits (`pz_check_addresses`). Each address must be 0 for `T = 0` and `s + T − 1` otherwise, within
     `[0, ⌈S/w⌉)`, and the run ranges must be pairwise disjoint;
   - reads the blocks at those addresses;
   - evaluates the built answer circuit, checking the count `G_A` (including the address gates) and the read
     count `R`;
   - compares with the direct trilinear answer;
   - runs the exact scan of the answer circuit and of the store circuit over all these executions.
6. **Precomputed answer, linearity-exhaustive** at `(1,1,3,2,2)`, `(2,1,3,2,4)`, `(2,1,5,2,4)`, `(1,1,5,3,2)`,
   `(2,2,3,2,4)`, `(1,1,5,2,8)`, `(2,1,3,3,16)`, `(1,1,3,1,2)`, `(2,1,5,1,4)`, `(2,2,3,1,4)` and `(2,1,7,3,2)`.
   These include `t = 1`, multi-group XOR chains, partial last groups and interior alignment gaps.
   - For a fixed query, the read addresses are fixed. The stored records, the read outputs and the answer are
     linear functions of `x` over F₂: every read returns stored bits that are linear forms of `x`, and every answer
     gate outside the address subcircuits is an XOR of such wires or an AND with a query bit.
   - So checking every query against the zero database and against each of the `n0` unit databases certifies the
     answer on every database.
   - This runs on 886,016 executions in total, with the same checks and the exact scans over them.
7. **Precomputed answer, sampled** at 13 more tuples: `(1,1,3,2,2)`, `(1,2,3,2,4)`, `(2,1,5,2,4)`, `(2,2,5,2,8)`,
   `(2,2,7,3,8)`, `(2,2,6,4,4)`, `(3,2,5,3,8)`, `(2,3,9,2,16)`, `(1,1,5,3,2)`, `(2,2,4,3,32)`, `(2,2,5,1,4)`,
   `(3,2,7,1,8)` and `(3,3,9,3,4)`. Each runs on `2 + 160 + n0 + 2·(K1 + K2 + K3)` structured and random
   executions, 4,252 in all, with the same checks and scans.
8. **Precomputed closed forms.** `S`, `R`, `G_A` (with `A`) and `G_P` equal the built circuits' values on 225
   tuples with `t = 1, …, 5`, and every read address is checked as in item 5.
9. **Address subcircuits** (`pz_addr_group_test`) for every group of `PZ_ADDR_CASES` = `(4,4,37,2,4)`,
   `(4,4,37,3,4)`, `(5,3,61,3,2)`, `(3,5,40,4,8)`, `(4,4,23,5,2)` and `(6,2,19,6,4)`, on every `T`: addresses,
   counts `A_g` and the exact scan. This is 1,768 group evaluations. These cases have many runs per group, with
   varied `β_s` and `h0`.

Some small cases have `K1K2 < w`, outside the theorem's range. There, structure 1 has a trailing gap. They run the
same code and check the same formulas, where `S` includes the general term `−(w·m1 − K1K2)`, which is 0 in the
range.

`listed_point_client_certificate()` is described in §4.5. It also runs `pz_addr_group_test` on every group of
the 3 listed points: 3,956 / 3,956 / 5,274 group evaluations, with `A = 0 / 2,967 / 3,295` address gates and no
removable gate. The answer and store circuits at the listed points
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

The groups have size `t`, except the last group of `a` (`1024 mod 3 = 1`) at `t = 3`.
- At `t = 2` every group has `A_g = 3`: `J_g = {0, 1}` and one OR.
- At `t = 3` every group of size 3 has `A_g = 5`, and the group of size 1 has none.

| id | `t` | groups (c; a) | `R_j = B_j` | `S` | `G_A` | `A` | `G_P` | `W` | `P` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `pcubez_1024_1024_954_t1` | 1 | 954; 1024 | 61,248 | 2,007,007,232 | 2,004,802,630 | 0 | 0 | 4,011,777,094 | 2,007,007,232 |
| `pcubez_1024_1024_954_t2` | 2 | 477; 512 | 30,624 | 3,010,494,464 | 1,004,464,093 | 2,967 | 1,000,341,504 | 2,007,951,325 | 4,010,835,968 |
| `pcubez_1024_1024_954_t3` | 3 | 318; 342 | 20,436 | 4,681,662,464 | 671,668,517 | 3,295 | 2,666,274,816 | 1,341,315,365 | 7,347,937,280 |

**Headline point** (the declared `depir_point` check): `pcubez_1024_1024_954_t2`, with `G1 = 477`, `G2 = 512`.
- `R_j = 477·32 + 512·30 = 30,624`.
- `S = 32768·(1 + 32·477·3 + 30·512·3) = 3,010,494,464`.
- `G_A = 480·2^20 + 512·976,896 + 1023·954 − 2048 + 2,967 = 1,004,464,093`.
- `G_P = 477·2^20 + 512·976,896 = 1,000,341,504`.

| W | S | C | L | P |
|---|---|---|---|---|
| 32768·30,624 + 1,004,464,093 = 2,007,951,325 | 3,010,494,464 | 6,004 | 15,295 | 4,010,835,968 |

All 3 points satisfy `5·10^8 ≤ S ≤ 10^14` (rules §4.3).

## 7. Relation to published work

- **The cube scheme.** The two-server dimension-3 cube scheme of Chor, Goldreich, Kushilevitz and Sudan
  (*Private Information Retrieval*, FOCS 1995 / J. ACM 1998), with the exact client of submission 887b6a14
  (unchanged).
- **The preprocessing.** That of Beimel, Ishai and Malkin (*Reducing the Servers' Computation in Private
  Information Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004): the servers store the XOR of
  every subset of every group of `t` coordinates. This replaces `t` AND/XOR steps per bit by one read.
- **The precomputed cube.** This is the layout of submission 976cf5d3 by the same solver (structures over groups
  of `c` and of `a`), restated in full here.
- **What is new here.**
  - The read address is computed (rules §3), so the `G1 + G2` groups' empty-subset records (`m` blocks each) are
    replaced by one shared zero block. Each read is redirected to it when its group's query bits are 0, by an
    address subcircuit of at most `2t_g − 1` gates per group, shared by the group's runs.
  - At `t = 1` the redirect needs no gate. The offset is the query bit times the run start. Compared with the plain
    cube (submission 887b6a14: `W = 5,005,898,822`, `S = 1,000,341,504`), this gives `W = 4,011,777,094` at `S = 2,007,007,232`.
  - At `t = 2, 3` storage drops from `w·(m1·Σ_g 2^{t_g} + m2·Σ_g 2^{t_g})` to
    `w·(1 + m1·Σ_g (2^{t_g} − 1) + m2·Σ_g (2^{t_g} − 1))`, roughly by the factor `(2^t − 1)/2^t`, against 976cf5d3: `S = 3,010,494,464` against
    4,013,948,928, and 4,681,662,464 against 5,351,276,544. `W` grows by 2,967, resp. 3,295 address gates.

No asymptotic claims are made. All counts are exact (closed forms and the recursion `RDec`).
