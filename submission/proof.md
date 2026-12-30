# The two-server cube scheme (CGKS, dimension 3) with exact concrete costs

> Written against `rules.md` revision 6.4, sections 2 to 8. Every quantity below is an exact value for the circuits
> described; no upper bounds are used. `costs.py` evaluates the cost theorem (§5) and lists the one native point
> (§6). No prior results are cited.

Notation. `w = 32768`. Bits are XOR-ed over F₂. `e_t` is the unit vector with a single 1 at position `t`. A
*literal* is a wire `u` or its negation; `(u, 1)` means `u` and `(u, 0)` means `¬u`. A gate is any two-input
Boolean function and costs 1. Wires, fan-out and constants are free (rules §3). Every "chain" or "tree" below of
`t` terms uses exactly `t − 1` two-input gates.

## 0. The theorem

**Parameters and range.** Integers `k1 ≥ 1`, `k2 ≥ 1` and `K3 ≥ 2`. Put `K1 = 2^{k1}`, `K2 = 2^{k2}` and
`k3 = ⌈log₂ K3⌉`, so that `2^{k3−1} < K3 ≤ 2^{k3}`, and `n0 = K1·K2·K3`. The pair `(k3, K3)` must be
**admissible**. This is defined recursively:

- `(1, 2)` is admissible.
- For `k ≥ 2` and `2^{k−1} < K ≤ 2^k`, put `lo = ⌈k/2⌉`, `hi = k − lo`, `K_hi = ⌈K/2^{lo}⌉` and
  `ρ = K − (K_hi − 1)·2^{lo}`. Then `(k, K)` is admissible iff `ρ ≥ 2`, `(ρ = 2^{lo} or K_hi ≥ 3)`, and
  `(hi, K_hi)` is admissible.

Every power of two `K = 2^k` is admissible. The condition rules out removable gates in the decoder of §4.3 when
the index range is restricted (§4.5).

**Theorem.** For every parameter triple in this range there is a two-server PIR scheme for `n0`-bit databases with
**perfect correctness** (`ε_c = 0`) and **perfect privacy** (`ε_p = 0`). Both servers are identical, and their
circuits have exactly

| Quantity | Value (each server `j = 1, 2`) |
|---|---|
| `S_j` | `n0` |
| `R_j` | `⌈n0/w⌉` |
| `B_j` | `⌈n0/w⌉` |
| `U_j` | `n0` |
| `G_A,j` | `4·K1·K2·K3 + 4·K1·K2 − K1 − K2 − K3` |
| `G_P,j` | `0` |
| `C_q,j` | `K1 + K2 + K3` |
| `C_a,j` | `K1 + K2 + K3` |

and the client has

    G_Q = Dec(k1) + K1 + Dec(k2) + K2 + RDec(k3, K3) + K3,
    G_R = 3·(K1 + K2 + K3) − 1,

where `RDec(1, 2) = 0`, and for admissible `(k, K)` with `k ≥ 2`,
`RDec(k, K) = K + RDec(lo, 2^{lo}) + RDec(hi, K_hi)` (`lo`, `hi`, `K_hi` as above), and `Dec(k) = RDec(k, 2^k)`.
For example `Dec(1) = 0`, `Dec(2) = 4`, `Dec(3) = 12`, `Dec(5) = 48`, `Dec(10) = 1,120` and
`RDec(10, 954) = 1,048`. The scored costs are therefore

    W = w·⌈n0/w⌉ + G_A,   S = n0,   C = 2·(K1 + K2 + K3),   L = G_Q + G_R,   P = n0.

## 1. The scheme

**Index.** The index `i < n0` arrives as `ℓ = k1 + k2 + k3` wires. This equals `⌈log₂ n0⌉` because
`2^{ℓ−1} < n0 ≤ 2^ℓ`. Write `i = c·K1K2 + b·K1 + a` with `a < K1`, `b < K2` and `c < K3`. Then `a` is the low
`k1` wires, `b` the next `k2` wires and `c` the top `k3` wires, so the split is pure wiring. For a valid index
(`i < n0`) we have `c < K3`, and `a`, `b`, `c` range over all of `[K1] × [K2] × [K3]`. Write `x_{c,b,a}` for
`x_i`.

**Stored structure (both servers).** `DS_j = x`: stored bit position `i` holds `x_i`. So `S_j = n0` and
`G_P,j = 0`.

**Trilinear form.** For `α ∈ {0,1}^{K1}`, `β ∈ {0,1}^{K2}` and `γ ∈ {0,1}^{K3}` put

    Φ(α, β, γ) = ⊕_{a,b,c} α_a β_b γ_c x_{c,b,a}.

**Query.** The client draws `α, β, γ` uniformly (that is, `K1 + K2 + K3` fair coins). It sends
`q_1 = (α, β, γ)` to server 1 and `q_2 = (α ⊕ e_{a}, β ⊕ e_{b}, γ ⊕ e_{c})` to server 2.

**Answer.** Server `j` receives `q_j = (α', β', γ')`. It reads every block of `DS_j` and returns the three vectors

    F_A[a'] = ⊕_{b,c} β'_b γ'_c x_{c,b,a'}   (a' < K1),
    F_B[b'] = ⊕_{a,c} α'_a γ'_c x_{c,b',a}   (b' < K2),
    F_C[c'] = ⊕_{a,b} α'_a β'_b x_{c',b,a}   (c' < K3).

Equivalently, `F_A[a'] = Φ(α' ⊕ e_{a'}, β', γ') ⊕ Φ(α', β', γ')`, and similarly for `F_B` and `F_C`. The
answer has `K1 + K2 + K3` bits.

**Reconstruction.** Let `F^1` and `F^2` be the two answers. The client outputs

    F^1_A[a] ⊕ F^2_A[a] ⊕ F^1_B[b] ⊕ F^2_B[b] ⊕ F^1_C[c] ⊕ F^2_C[c].

## 2. Correctness

Fix `x`, `i = (c, b, a)` and the coins. Put `α' = α ⊕ e_a`, `β' = β ⊕ e_b` and `γ' = γ ⊕ e_c`. Each coordinate
pair below differs in exactly one position, so linearity of `Φ` in each argument gives

- `F^1_A[a] ⊕ F^2_A[a] = ⊕_{b'',c''} (β_{b''}γ_{c''} ⊕ β'_{b''}γ'_{c''}) x_{c'',b'',a}`,
- `F^1_B[b] ⊕ F^2_B[b] = ⊕_{a'',c''} (α_{a''}γ_{c''} ⊕ α'_{a''}γ'_{c''}) x_{c'',b,a''}`,
- `F^1_C[c] ⊕ F^2_C[c] = ⊕_{a'',b''} (α_{a''}β_{b''} ⊕ α'_{a''}β'_{b''}) x_{c,b'',a''}`.

Directly: the output is `⊕_{s ∈ {0,1}^3} Φ(α ⊕ s_1 e_a, β ⊕ s_2 e_b, γ ⊕ s_3 e_c)`. This is the third mixed
difference of the trilinear form `Φ` in the directions `e_a, e_b, e_c`, which equals the coefficient
`x_{c,b,a}`.

To see that the three sums give these eight terms:

- Server 1's `F^1_A[a] = Φ(α⊕e_a, β, γ) ⊕ Φ(α, β, γ)`, and likewise for `B` and `C`.
- Server 2's `F^2_A[a] = Φ(α', β', γ') ⊕ Φ(α, β', γ')`, since `α' ⊕ e_a = α`, and likewise for `B` and `C`.
- In the XOR of these six values, `Φ(α, β, γ)` and `Φ(α', β', γ')` each appear three times, which is an odd
  number, so each counts once. The other six terms are the six remaining corners of the cube
  `{α, α'} × {β, β'} × {γ, γ'}`, each exactly once. So the output is the XOR of all eight corners, each counted
  once.

By trilinearity, `⊕` over those corners equals
`⊕_{a'',b'',c''} (α_{a''} ⊕ α'_{a''})(β_{b''} ⊕ β'_{b''})(γ_{c''} ⊕ γ'_{c''}) x_{c'',b'',a''} = x_{c,b,a}`,
because `α ⊕ α' = e_a`, `β ⊕ β' = e_b` and `γ ⊕ γ' = e_c`. This holds for every database, index and coin string:
`ε_c = 0`, `kc = "perfect"`. (`costs.small_case_test()` also checks it exhaustively at small parameters.)

## 3. Privacy

Server 1's query is `(α, β, γ)`, uniform on `{0,1}^{K1+K2+K3}` for every index. Server 2's query is that uniform
vector XOR-ed with a fixed vector, so it is also uniform for every index. The servers use no coins. The blocks read
are all blocks at constant addresses, and the answer is a fixed function of `DS_j` and the query. So each server's
view has the same distribution for every two indices: `ε_p = 0`, `kp = "perfect"`.

## 4. Circuits and exact gate counts

### 4.1 Preprocessing and layout

`DS_j` is the database itself (wiring): `S_j = n0` and `G_P,j = 0`. Block `t` holds stored positions
`[t·w, (t+1)·w)`. The last block `⌈n0/w⌉ − 1` holds `n0 − w·(⌈n0/w⌉ − 1)` stored bits, and its positions
`≥ n0` read as constant zeros (rules §3). These zero wires are not used.

### 4.2 Answer: `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`, `G_A,j = 4K1K2K3 + 4K1K2 − K1 − K2 − K3`

The answer circuit has `⌈n0/w⌉` read nodes at the distinct constant addresses `0, …, ⌈n0/w⌉ − 1`. The data wire
`x_i` is output bit `i mod w` of read node `⌊i/w⌋`, so `B_j = R_j`. Every stored bit feeds a gate (step 1 below),
so `U_j = n0`. The gates are:

1. `Q[b][a] = ⊕_{c = 0..K3−1} (γ'_c ∧ x_{c,b,a})`: `K3` ANDs and a chain of `K3 − 1` XORs, for each of the
   `K1K2` pairs `(b, a)`. That is `K1K2(2K3 − 1)` gates.
2. `F_B[b] = ⊕_{a} (α'_a ∧ Q[b][a])`: `K2(2K1 − 1)` gates.
3. `F_A[a] = ⊕_{b} (β'_b ∧ Q[b][a])`: `K1(2K2 − 1)` gates.
4. `μ[b][a] = α'_a ∧ β'_b`: `K1K2` gates.
5. `F_C[c] = ⊕_{(b,a)} (μ[b][a] ∧ x_{c,b,a})`: `K3(2K1K2 − 1)` gates.

Each output equals its definition in §1. For example `F_B[b] = ⊕_a α'_a ⊕_c γ'_c x_{c,b,a}`. No gate has a
constant input or two equal inputs, and no two gates have the same `(function, inputs)`, so nothing folds or
merges. The total is

    K1K2(2K3−1) + K2(2K1−1) + K1(2K2−1) + K1K2 + K3(2K1K2−1) = 4K1K2K3 + 4K1K2 − K1 − K2 − K3.

The answer `(F_A, F_B, F_C)` has `C_a,j = K1 + K2 + K3` bits, and `W_j = w·⌈n0/w⌉ + G_A,j`.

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

1. **Kind 1 (stored bits).** Every stored bit `x_i` feeds the AND gate `γ'_c ∧ x_{c,b,a}` of step 1 on every
   execution. The tail of the last block, beyond `S_j`, is not stored.
2. **Kind 2 (message bits).**
   - Query bit `α'_a` feeds step 2 and step 4.
   - Changing `α'_a` alone changes `F_B[b]` whenever `Q[b][a] = 1`, so it is not ignored. Likewise for `β'`
     and `γ'`.
   - Answer bit `F_A[a']` is used by the client whenever the index has `a = a'`, and similarly for `F_B` and
     `F_C`. Every value occurs for a valid index.
   - No message bit equals another bit of the same message on every execution. The query bits are independent
     coins, or coins XOR-ed with distinct minterms. The answer bits `F_A[a']`, `F_B[b']` and `F_C[c']` are
     distinct functions of `(x, q)`: they depend on disjoint "fibres" of `x`.
3. **Kind 3 (removable gates and reads).** No read can be removed: each read feeds stored bits into gates. For
   gates we show that replacing a gate by `0`, `1`, an input `p`, `¬p`, the other input `q`, or `¬q` changes some
   output on some valid execution.
   - *Server circuit, AND gates* `γ'_c ∧ x_{c,b,a}`, `α'_a ∧ Q[b][a]`, `β'_b ∧ Q[b][a]`, `α'_a ∧ β'_b`, and
     `μ[b][a] ∧ x_{c,b,a}`.
     - Take the database `e_{(c,b,a)}`, with a single 1 at `(c, b, a)`, or `0`. Then the gate's two inputs can
       be set independently to any of the four value pairs by choosing the query bits and the database:
       `Q[b][a] = γ'_c x_{c,b,a}` and `μ[b][a] = α'_a β'_b` are themselves controllable.
     - The gate's value reaches an output unchanged. For the step-1 AND, with `β'_b = 1` the output is
       `F_A[a] = Q[b][a] = γ'_c x_{c,b,a}`. For steps 2 and 3, `F_B[b]` and `F_A[a]` equal the gate. For steps 4
       and 5, `F_C[c] = μ[b][a] ∧ x_{c,b,a}`.
     - An AND `y = p ∧ q` with independent controllable inputs differs from `0` at `(1,1)`, from `1` at
       `(0,0)`, from `p` and from `¬q` at `(1,0)`, from `q` and from `¬p` at `(0,1)`.
   - *Server circuit, XOR chain gates* `y = s ⊕ t`, where `s` is the partial sum of earlier terms and `t` is the
     next term.
     - Use a database with at most two 1s: one in an earlier term's position and one in `t`'s position. Set
       every relevant query bit to 1. Then `s` and `t` take any pair of values, and `y` reaches the chain's
       output unchanged, because every later term is 0.
     - An XOR with independent inputs differs from `0` at `(1,0)`, from `1` at `(0,0)`, from `s` and from `¬t`
       at `(0,1)`, from `t` and from `¬s` at `(1,0)`. (For `¬t` at `(0,1)`: `y = 1` and `¬t = 0`.)
   - *Client circuits.* The decoders are scanned exactly over their whole domain `[0, K)` for every admissible
     `(k, K)` with `k ≤ 8` (`costs.small_case_test()`, part 1, 80 cases). This includes all the structures of
     `(10, 1024)` and `(10, 954)`:
     - `(10, 954)` splits into a full 5-bit low decoder and a 5-bit decoder for 30 values;
     - that 5-bit decoder splits into a full 3-bit decoder and a full 2-bit decoder;
     - `(5, 30)` is among the 80 scanned cases, and so is `(5, 32)`.

     At the top level, the gate for `v = (v_lo, v_hi)` is `P ∧ Q`, with `P = [low = v_lo]` and
     `Q = [high = v_hi]`, and the state literal `[d = v]` is an output of the query circuit. That gate differs:
     - from `0` at `d = v`;
     - from `1` at any `d ≠ v`;
     - from `¬P` at any `d` with `P = 0`, and from `¬Q` at any `d` with `Q = 0`;
     - from `P` at some valid `d` with the same low part and a different high part. This exists because column
       `v_lo` has `K_hi ≥ 3` valid high values when `ρ < 2^{lo}`, and `K_hi ≥ 2` otherwise;
     - from `Q` at some valid `d` with the same high part and a different low part. This exists because every
       row has at least `ρ ≥ 2` valid low values.

     These are exactly the admissibility conditions; recursion covers the high decoder. The XOR gates
     `α_t ⊕ L_A[t]` differ from `0`, `1`, `α_t`, `¬α_t`, `L_A[t]` and `¬L_A[t]` on suitable `(index, coin)` pairs.
     The reconstruction gates are handled exactly as in the selector argument: `V[t]` is controlled by the
     database at a position whose coordinate is `t`, `L[t]` by the index, and the one-hot structure makes every
     OR-tree node observable.

     Beyond these arguments, `costs.py` certifies mechanically that **no client gate at the listed point**
     `(k1, k2, K3) = (10, 10, 954)` is removable, under the strict reviewer standard. The mode
     `listed_point_client_certificate` builds the actual 6,290-gate query circuit and the 9,005-gate
     reconstruction circuit. It runs the protocol on 36,864 valid executions:
     - 3,072 indices, the union of three affine families `t ↦ (c, b, a) = (m_c t + o_c, m_b t + o_b, m_a t + o_a)`,
       each covering every value of `a`, `b` and `c`;
     - coin strings `0` and `1^{3002}`;
     - the databases `{}`, `{i}`, `{(c, b, a+1)}`, `{(c, b+1, a)}`, `{(c+1, b, a)}` (mod the sizes) and
       `{i, (c, b, a+1)}`.

     On these executions it checks two things for every gate. First, for every replacement in
     `{0, 1, a, ¬a, b, ¬b}` there is an execution where an output changes. Second, the gate's value column differs
     from the column of every other non-descendant wire of its circuit, and from that column's negation, on some
     execution. This is an explicit refutation certificate, giving 0 removable gates. The same strict scan is
     used in all small-case tests (§4.6).
   - *No server gate equals another existing wire.* Index the server gates by the polynomial over F₂ in the
     variables `x`, `α'`, `β'` and `γ'` that each one computes. Every gate computes a distinct nonzero multilinear
     polynomial, and the polynomial of a wire's negation is `1 ⊕` that polynomial. Two different multilinear
     polynomials differ as functions on the cube, and every assignment of `x` and the query is a valid execution
     (the server's input is any database and any query string). So no gate equals another wire or its negation.
     The polynomials are:
     - `γ'_c x_{c,b,a}`, a single monomial;
     - the chain prefixes `⊕_{c ≤ t} γ'_c x_{c,b,a}`, distinct for distinct `(b, a, t)`;
     - `α'_a Q[b][a]` and `β'_b Q[b][a]`, which are distinct (`K1, K2 ≥ 2`) and distinct from every other wire;
     - their prefixes, which carry distinct sets of monomials;
     - `μ = α'_a β'_b`, of degree 2 with no `x`;
     - `μ[b][a] x_{c,b,a}` and the `F_C` prefixes, which are the only monomials of the form `α'β'x`.

     No polynomial is constant, and none equals `1 ⊕` another, because none has a constant term. Distinct gates
     carry distinct sets of monomials; the only wires sharing a monomial are a chain prefix and its descendants.
     The exhaustive scan of §4.6 also checks this mechanically at the smallest parameters, and the witness scans
     at seven more parameter triples.
4. **Kind 4 (static duplicate reads).** All read addresses are distinct constants.
5. **Kind 5.** There are no subcircuits whose only effect is to add error or leakage: the errors are zero.

### 4.6 Cost script and small-case test

`costs.py` builds every circuit gate by gate, using a builder that folds constants and merges identical gates
exactly like `checkers/reference_circuits.py`. It evaluates the closed forms of §0 in `point()`.
`small_case_test()` checks the following:

1. **Decoders.** For every admissible `(k, K)` with `k ≤ 8` (80 cases), the decoder is evaluated on every value
   `v < K`. Its literals are exactly the minterms, its gate count equals `RDec(k, K)`, and the exact single-gate
   scan finds no removable gate.
2. **Exhaustive protocol** at `(k1, k2, K3) = (1, 1, 2)`. This covers every index, every coin string and every
   database, 131,072 executions, through the built query circuit, direct answers and the built reconstruction
   circuit:
   - `q_2 = q_1 ⊕ (e_a, e_b, e_c)`, the state literals are the minterms, and the output is `x_i`;
   - the built answer circuit equals the direct formula on every query and every database (16,384 executions);
   - the exact kind-3 scan of all three circuits over all these executions finds 0 removable gates. This scan
     also checks that no gate equals another non-descendant wire or its negation.
3. **Witness-certified protocol** at 7 larger cases, `(1,1,4)`, `(1,2,8)`, `(2,2,14)`, `(3,3,15)`,
   `(2,3,26)`, `(3,2,30)` and `(2,2,2)`. These include non-power-of-two admissible `K3`. Every index is run with
   coin strings `0`, `1^{nc}` and three pseudo-random ones, and with the structured databases above. The
   answer circuit is run on 128 random and sparse `(query, database)` samples. All outputs are correct, and every
   replacement of every gate in all three circuits is refuted by some execution.
4. **Closed-form counts.** The built circuits' gate counts equal `G_A`, `G_Q` and `G_R` on 144 parameter triples.
   For the answer circuit this goes up to `n0 = 4096`.

`listed_point_client_certificate()` runs separately and is described in §4.5. The answer circuit at the listed
point (about `4·10^9` gates) is not built. Its count is the closed form of §4.2, and it has the same uniform
structure as the built and checked small instances.

## 5. The cost theorem

Collecting §4:

- `S_j = n0`, `R_j = B_j = ⌈n0/w⌉`, `U_j = n0`;
- `G_A,j = 4K1K2K3 + 4K1K2 − K1 − K2 − K3`, `G_P,j = 0`;
- `C_q,j = C_a,j = K1 + K2 + K3`;
- `G_Q` and `G_R` as in §0;
- perfect correctness and privacy.

The two servers are identical.

## 6. Native point

There is one native point, `(k1, k2, K3) = (10, 10, 954)`, so `K1 = K2 = 1024` and `K3 = 954`, with `k3 = 10`.
Admissibility of `(10, 954)`:

- `lo = hi = 5`, `K_hi = 30`, `ρ = 954 − 29·32 = 26 ≥ 2`, and `K_hi ≥ 3`.
- `(5, 30)`: `lo = 3`, `hi = 2`, `K_hi = 4`, `ρ = 30 − 24 = 6 ≥ 2`, and `K_hi ≥ 3`.
- `(2, 4)` is a power of two.

The quantities at this point are:

- `n0 = 1024·1024·954 = 1,000,341,504 ≥ 10^9`; this is a pad conversion with no conversion overhead
  (rules §5.1);
- `R_j = B_j = n0 / 32768 = 30,528`, `S_j = U_j = 1,000,341,504`;
- `G_A,j = 4·1,000,341,504 + 4·1,048,576 − 3,002 = 4,005,557,318`;
- `C_q,j = C_a,j = 3,002`;
- `G_Q = 1,120 + 1,024 + 1,120 + 1,024 + 1,048 + 954 = 6,290`, and `G_R = 3·3,002 − 1 = 9,005`.

Scored costs at `n = 10^9`:

| W | S | C | L | P |
|---|---|---|---|---|
| 32768·30,528 + 4,005,557,318 = 5,005,898,822 | 1,000,341,504 | 6,004 | 15,295 | 1,000,341,504 |

The storage limits of rules §4.3 hold: `5·10^8 ≤ S ≤ 10^14`, and also `10·S ≤ 11·n`. All declared integers are far
below `10^60`. No direct sums are nominated.

## 7. Relation to published work

- **Source.** This is the cube scheme of Chor, Goldreich, Kushilevitz and Sudan (*Private Information Retrieval*,
  FOCS 1995 / J. ACM 1998) in dimension 3. Its eight virtual servers are simulated by two real servers, each
  answering for its own corner and the three corners at Hamming distance 1. The scheme reaches the classical
  `O(n^{1/3})` two-server communication; here that is `C = 6,004` bits at `n = 10^9`.
- **What is new here.** This submission adds the following:
  - the exact concrete accounting in this model: block reads, an exact `4n + O(n^{2/3})` server circuit that
    shares the `γ`-fold between `F_A` and `F_B`, and the observation that the servers need not send their own
    corner value, since it cancels;
  - a client whose decoder minterms serve both the query (`q_2 = q_1 ⊕ unit vectors`) and the selection of the
    three needed answer bits, for 15,295 gates in total;
  - the admissibility condition for restricted-range decoders;
  - the irredundancy arguments and certificates.

  No new mathematical claim is made.
