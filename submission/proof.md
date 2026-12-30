# Square-root PIR with precomputed group subset sums (4 KiB rows): 21 points with C between 63,286 and 63,302 bits

Notation:
- `w = 32768` is the block width (rules §3). A *row* is `w` consecutive database bits.
- `⌈·⌉` and `⌊·⌋` are ceiling and floor.
- `ℓ = ⌈log₂ n0⌉` is the number of index wires.
- A *literal* is a wire or its negation.
- `[P]` is 1 if `P` holds and 0 otherwise.
- `e_b ∈ {0,1}^{K1}` is the `b`-th unit vector.

All circuits are built by the folding/merging builder `costs.Circuit`, with the semantics of
`checkers/reference_circuits.py`. All counts are exact expressions: closed forms, and the explicit recursions
`Dec` and `PDec` of §0. Their circuits are also built and tested (§7).

## 0. The theorem

Fix integers `t ≥ 2` and `G ≥ 2`, or `K1 ≥ 2` for scheme P. Put `K1 = G·t` for scheme `Q_t` and `n0 = K1·w`. Put
`λ_b = ⌈log₂ K1⌉ = ℓ − 15` and `λ_s = 8`. Both schemes are two-server PIR schemes for `n0`-bit databases. They are
perfectly correct and perfectly private (`ε_c = ε_p = 0`), with the per-server quantities below. Both servers are
identical.

| quantity | scheme `Q_t` (`t ≥ 2`, `G ≥ 2`) | scheme P (`K1 ≥ 2`) |
|---|---|---|
| `S_j` | `G·2^t·w` | `K1·w` |
| `R_j = B_j` | `G` | `K1` |
| `U_j` | `G·w` | `K1·w` |
| `G_A,j` | `(G − 1)·w` | `(2·K1 − 1)·w` |
| `G_P,j` | `G·w·(2^t − t − 1)` | `0` |
| `C_q,j` | `K1 = G·t` | `K1` |
| `C_a,j` | `w` | `w` |

The client costs are the same for both schemes:

    G_Q = K1 + PDec(λ_b, K1),
    G_R = w + Dec(λ_s) + 2^{15−λ_s}·(2^{λ_s+1} − 1) + 3·(2^{15−λ_s} − 1) = 32,768 + 304 + 65,408 + 381 = 98,861,

where `Dec` and `PDec` are given exactly by these recursions:
- `Dec(1) = 0` and `Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)` for `k ≥ 2`.
- For `2^{λ−1} < N ≤ 2^λ`: `PDec(1, 2) = 0`. For `λ ≥ 2`, put `lo = ⌈λ/2⌉`, `hi = ⌊λ/2⌋`, `H = ⌈N/2^lo⌉` and
  `c = N − (H − 1)·2^lo`. Then

      PDec(λ, N) = N − [c = 1] − [H = 2]·(2^lo − c) + PDec(hi, H) + PDec(lo, 2^lo).

`PDec(k, 2^k) = Dec(k)`. **Listed instances:**
- scheme P with `K1 = 30,518`;
- scheme `Q_t` for every `t = 2, 3, …, 21` with `G = ⌈10^9/(t·w)⌉`.

All 21 have `10^9 ≤ n0 < 1.0006·10^9` (§6). `costs.py` evaluates exactly these expressions (`p_point`, `q_point`).

The scored costs of every point follow from rules §4.2:

    W = w·R_j + G_A,j,   S = S_j,   C = C_q,j + C_a,j,   L = G_Q + G_R,   P = S_j + G_P,j.

These are:
- **`Q_t`:** `W = (2G − 1)·w`, `C = G·t + w`, `P = G·w·(2^{t+1} − t − 1)`;
- **P:** `W = (3·K1 − 1)·w`, `C = K1 + w`, `P = K1·w`.

## 1. The schemes

**Layout of the database.** `x ∈ {0,1}^{n0}` is cut into `K1` rows, `row_b = x[b·w, (b+1)·w)`. The index splits by
wiring as `i = b·w + a`:
- `a = i mod w` is the low 15 index wires;
- `b = ⌊i/w⌋ < K1` is the high `ℓ − 15 = λ_b` wires.

Since `n0 = K1·w` with `w = 2^15`, `ℓ = 15 + ⌈log₂ K1⌉`.

**Scheme `Q_t`.** Row `b = g·t + j` (`0 ≤ j < t`) is position `j` of group `g ∈ [0, G)`. A subset `T` of the
positions is read as the `t`-bit integer `Σ_{j∈T} 2^j`. Define the **group subset sums**

    X_g(T) = ⊕_{j ∈ T} row_{g·t+j}        (a w-bit row; X_g(∅) = 0^w),

and note that `X_g(T) ⊕ X_g(T') = X_g(T △ T')`, where `△` is symmetric difference, i.e. bitwise XOR of the integers.
- **Storage (both servers).** `DS_j` consists of `G·2^t` blocks, and block `g·2^t + T` holds `X_g(T)` (aligned).
  So `S_j = G·2^t·w`.
- **Query.** The client draws coins `s ∈ {0,1}^{K1}` and sends `q_1 = s` and `q_2 = s ⊕ e_b`. Server `j` reads the
  query bits `q_j[g·t], …, q_j[g·t + t − 1]` as the integer `T_g`.
- **Answer.** Server `j` reads block `g·2^t + T_g` for every `g`, at constant base `g·2^t` with the `t` query wires
  of group `g` as offset, and returns `a_j = ⊕_g X_g(T_g)` (`w` bits).
- **Reconstruction.** The client computes `y = a_1 ⊕ a_2` and outputs `y_a`.

**Scheme P (plain square root).**
- **Storage.** `DS_j = x` (`K1` blocks, block `b` is `row_b`).
- **Query.** As above.
- **Answer.** `a_j = ⊕_b (q_j[b] ∧ row_b)`, with one read of block `b` at constant address `b` for every `b`.
- **Reconstruction.** As above.

## 2. Correctness

**Lemma 1.** For every database, every index `i = b·w + a < n0` and every coin string `s`, `a_1 ⊕ a_2 = row_b`. So
the output `y_a = x_i` with probability 1: `ε_c = 0`, declared `kc = "perfect"`.

*Proof.*
- **Scheme `Q_t`.** `q_1` and `q_2` agree outside bit `b`. So `T_g^{(1)} = T_g^{(2)}` for every group `g ≠ g_b`,
  and `T_{g_b}^{(1)} △ T_{g_b}^{(2)} = {j_b}`, where `b = g_b·t + j_b`. By linearity,
  `a_1 ⊕ a_2 = ⊕_g X_g(T_g^{(1)} △ T_g^{(2)}) = X_{g_b}({j_b}) = row_b`.
- **Scheme P.** `a_1 ⊕ a_2 = ⊕_{b'} ((s_{b'} ⊕ [b' = b]) ∧ row_{b'}) ⊕ (s_{b'} ∧ row_{b'}) = row_b`. ∎

## 3. Privacy

Server `j`'s view is `DS_j`, the query `q_j`, the blocks it reads and its answer. The addresses read and the answer
are fixed functions of `(DS_j, q_j)`.
- `q_1 = s` is uniform on `{0,1}^{K1}` for every index.
- `q_2 = s ⊕ e_b` is uniform for every index, since `s ↦ s ⊕ e_b` is a bijection.

So for every database and every two indices, each server's view has the same distribution: statistical distance 0,
`ε_p = 0`, declared `kp = "perfect"`. The coins are `K1` independent uniform bits, used as they are.

## 4. Circuits and exact counts

### 4.1 Preprocessing: `S_j`, `G_P,j`

- **Scheme `Q_t`** (`costs.build_preprocess_q`). For every group `g` and bit position `u < w`:
  - `X_g(∅)[u] = 0` is a constant, so no gate;
  - `X_g({j})[u] = x[(g·t + j)·w + u]` is a wire, so no gate;
  - for `|T| ≥ 2`, `X_g(T)[u] = X_g(T ∖ {max T})[u] ⊕ row_{g·t + max T}[u]` is one XOR gate.

  So `G_P,j = G·w·(2^t − t − 1)`. These XOR gates compute pairwise distinct non-zero linear forms of `x`. No two
  coincide, none is constant, and none equals an input wire or the negation of another wire, so nothing folds or
  merges. Every gate is a stored output.

  Storing writes `S_j = G·2^t·w` bits, so `P = S_j + G_P,j`.
- **Scheme P.** `DS_j = x` by wiring: `G_P,j = 0` and `S_j = K1·w`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

- **Scheme `Q_t`** (`costs.build_answer_q`).
  - **Reads.** `G` read nodes. Read `g` has the constant base `g·2^t` and the offset `T_g`, the `t` query wires of
    group `g` in order of significance. This is an unsigned binary number with no gates, as rules §3 allows.
  - **Addresses.** The address lies in `[g·2^t, (g+1)·2^t) ⊆ [0, G·2^t) = [0, S_j/w)`. The `G` addresses are in
    disjoint ranges, so they are pairwise distinct on every execution: `B_j = R_j = G`.
  - **Gates.** The answer is `acc_0 = read_0` and `acc_g = acc_{g−1} ⊕ read_g` bitwise, for `g = 1, …, G − 1`:
    `(G − 1)·w` XOR gates, so `G_A,j = (G − 1)·w`.
  - **Bits used.** Every output wire of every read feeds an XOR gate, so `U_j = G·w`. These are positions below
    `S_j`, a multiple of `w`.
- **Scheme P** (`costs.build_answer_p`).
  - **Reads.** `K1` reads at the constant addresses `0, …, K1 − 1`, so `B_j = R_j = K1` and `U_j = K1·w`.
  - **Gates.** `acc_0 = q[0] ∧ read_0` and `acc_b = acc_{b−1} ⊕ (q[b] ∧ read_b)`: `K1·w` ANDs and `(K1 − 1)·w` XORs.
    So `G_A,j = (2K1 − 1)·w`.

### 4.3 Query: `G_Q`

The query circuit (`costs.build_query`) has inputs the `ℓ` index wires and the `K1` coins `s`.
- **`q_1 = s`.** The coin wires are passed through, with no gate.
- **`q_2`.** A partial decoder on the `λ_b` wires of `b` outputs literals `e_v = [b = v]` for every `v < K1`.
  Then `q_2[v] = s_v ⊕ e_v` is one gate per `v`: an XOR, or an XNOR if `e_v` is a negated literal. These are
  `K1` gates.
- **`b` is always valid.** Since `i < n0 = K1·w`, `b < K1` on every valid execution. The `λ_b` wires satisfy
  `2^{λ_b − 1} < K1 ≤ 2^{λ_b}`.

**The partial decoder** (`costs.build_pdec(bits, N)`, `λ = |bits|`, `2^{λ−1} < N ≤ 2^λ`). Its valid inputs are the
values `v < N`. It returns a literal `e_v` with `e_v = [input = v]` on every valid input.
- **`λ = 1`** (`N = 2`): `e_0 = ¬x_0`, `e_1 = x_0`, with no gate.
- **`λ ≥ 2`.** Split the bits into the low `lo = ⌈λ/2⌉` and the high `hi = ⌊λ/2⌋` bits. Build a full decoder
  `ℓo(·)` on the low bits (`build_pdec(low, 2^lo)`) and a partial decoder `hı(·)` on the high bits with
  `H = ⌈N/2^lo⌉` values (`build_pdec(high, H)`). Note `2^{hi−1} < H ≤ 2^{hi}`, because `N > 2^{λ−1}`. Put
  `c = N − (H − 1)·2^lo ∈ [1, 2^lo]`, the number of valid low values under the top high value `H − 1`. For
  `v = h·2^lo + l < N`:
  - **(i)** if `c = 1` and `h = H − 1`: `e_v = hı(H − 1)`, with no gate;
  - **(ii)** if `H = 2`, `h = 0` and `l ≥ c`: `e_v = ℓo(l)`, with no gate;
  - **(iii)** otherwise: `e_v = hı(h) ∧ ℓo(l)`, one gate. The polarities of the two literals are absorbed into its
    truth table.

*Function.* On valid inputs:
- **(iii)** is `[high = h] ∧ [low = l] = [input = v]`.
- **(i)** The only valid input with high value `H − 1` is `(H − 1)·2^lo` (because `c = 1`), so `[high = H − 1]`
  equals `[input = v]`.
- **(ii)** If `H = 2` and `l ≥ c`, the only valid input with low value `l` has high value 0, so `[low = l]` equals
  `[input = v]`.
- The sub-decoders are valid on their own ranges: every low value occurs (`H ≥ 2`), and the high values are exactly
  `[0, H)`.

*Count.* There are `N − [c = 1] − [H = 2]·(2^lo − c)` gates of type (iii), plus the sub-decoders. The inputs of
every (iii) gate are a high literal and a low literal on disjoint wire sets. Distinct `v` give distinct
`(table, inputs)` keys, and no (iii) gate folds: neither input is constant, and the two inputs are not the same
wire. Every sub-decoder output is used:
- every `ℓo(l)` appears in some (iii) gate with `h = 0`, or is itself an output under (ii);
- every `hı(h)` appears in a (iii) gate with `l = 0`, or is itself an output under (i).

So `PDec` is exactly the recursion of §0. A full decoder is the case `N = 2^λ`: then `c = 2^lo`, and `H = 2`
forces `l ≥ c` to be impossible. So `PDec(k, 2^k) = 2^k + PDec(⌊k/2⌋, 2^{⌊k/2⌋}) + PDec(⌈k/2⌉, 2^{⌈k/2⌉}) =
Dec(k)`, which is the split-download decoder of `costs.build_decoder`.

So `G_Q = K1 + PDec(λ_b, K1)`. At the listed `K1` values `PDec(λ_b, K1)` lies between 30,978 and 30,994 (§6).

### 4.4 Reconstruction: `G_R`

The inputs are `a_1`, `a_2` (`w` wires each) and the index wires (`costs.build_reconstruct`).
- **(a) Row.** `y_u = a_{1,u} ⊕ a_{2,u}` for `u < w`: `w` XOR gates. By Lemma 1, on every valid execution
  `y = row_b`. With `i` fixed, `y` takes every value in `{0,1}^w` as the database varies.
- **(b) Selector.** This is the selector of the split download (submission a16375ca, Part II there), applied to
  the `w` wires `y` with index `a` and `λ_s = 8`. The construction is reproduced here.

  Write `a = r·2^{λ_s} + l`, where `l` is the low 8 index wires and `r` is index wires 8–14. All the runs
  `y[r·256, (r+1)·256)`, `r < 128`, are full.
  - **Decoder.** `Dec(8) = 304` gates give the minterms `L_v = [l = v]`, `v < 256`. These are AND gates of the
    recursive decoder.
  - **Runs.** For each run `r`, `T_{r,v} = L_v ∧ y_{r·256+v}` and `z_r = T_{r,0} ∨ … ∨ T_{r,255}`, a left-to-right
    OR chain: `128·(256 + 255) = 65,408` gates.
  - **Run multiplexer.** The reference multiplexer tree over `z_0, …, z_127`, indexed by `r`, has `127` MUXes of
    3 gates each (`MUX(s, u, v) = u ⊕ (s ∧ (u ⊕ v))`, the `M(R, 1)` construction of rules §5): `381` gates.
  - The output is `z_r = y_a`.

Total: `G_R = 32,768 + 304 + 65,408 + 381 = 98,861`. In general it is
`w + Dec(λ_s) + 2^{15−λ_s}(2^{λ_s+1} − 1) + 3(2^{15−λ_s} − 1)`. The circuit contains no NOT gate.

**Lemma 2.** On every valid execution the output is `y_a = x_i`.

*Proof.* Exactly one `L_v` is 1, namely `v = l`. So `z_r = y_{r·256+l}`, and the multiplexer tree selects `z_r` on
the run index `r` (the reference multiplexer-tree property). Lemma 1 gives `y_a = x_i`. ∎

## 5. No padding (rules §5)

**Kind 1 (stored bits).** Every stored bit is used on some execution.
- **Scheme `Q_t`.** Block `g·2^t + T` is read whenever `T_g = T`. That happens on some execution for every `T`:
  `q_1 = s` takes every value. All `w` of its output wires feed an XOR gate of the answer (`G ≥ 2`).
  - This includes the blocks `X_g(∅) = 0^w`. They hold the empty-subset sum that the linear layout requires, so
    that `X_g(T) ⊕ X_g(T') = X_g(T △ T')`. They are read on every execution with `T_g = ∅`, and their wires feed
    XOR gates.
  - There are no alignment gaps, headers or unused tails: every block is a full row.
- **Scheme P.** Every block is read on every execution and feeds an AND gate.

**Kind 2 (messages).**
- **Queries.**
  - Every query bit is used: in `Q_t`, as a read-address bit (changing it changes the block read, and hence the
    answer for some database); in P, as an AND input.
  - No two query bits are equal on every execution. The bits of `q_1` are independent coins. `q_2[v] = s_v ⊕ e_v`
    and `q_2[v'] = s_{v'} ⊕ e_{v'}` differ when `s_v ≠ s_{v'}` and `b ∉ {v, v'}`, since `K1 ≥ 2` and `b` ranges
    over `[0, K1)`. Each bit is also non-constant.
- **Answers.**
  - Every answer bit `a_j[u]` is used: it feeds `y_u`, which is selected when `a = u`.
  - Two answer bits `a_j[u]` and `a_j[u']` are different linear forms of the database (positions `u ≠ u'` of the
    rows), so they are not equal on every execution.

**Kind 3 (gates and reads).** For every gate, each replacement by `0`, `1`, `a`, `¬a`, `b`, `¬b` (`a`, `b` its
inputs) changes some output on some valid execution. No gate equals another non-descendant wire, or its negation,
on every valid execution. There are no NOT gates. Every read feeds gates.
- **Preprocessing** (`Q_t`). Each XOR gate is a stored output, so it is an output itself. `X_g(T)[u]` is a distinct
  non-constant linear form, and each replacement changes it for a suitable database: by a constant, take a database
  where it differs; by an input or its negation, take a database where the other input of the XOR is 1, or 0.
- **Answer, `Q_t`.** Take the gate `acc_g[u] = acc_{g−1}[u] ⊕ read_g[u]`.
  - The answer bit `a_j[u]` equals `acc_g[u] ⊕ (⊕_{g' > g} read_{g'}[u])`. With query bits making `T_{g'} = ∅` for
    every `g' > g`, the answer bit is `acc_g[u]` itself.
  - The two inputs are values in disjoint groups, set independently by the database once `T_0, …, T_g` are non-empty.
    So each replacement by `0`, `1`, an input or its negation changes the answer bit for a suitable database.
  - `acc_g[u]` is a sum over groups `0, …, g` and depends on the blocks read for all of them. So it equals no other
    wire, and no negated wire, on every execution.
- **Answer, P.** Take `m_b[u] = q[b] ∧ read_b[u]` and `acc_b[u] = acc_{b−1}[u] ⊕ m_b[u]`. With `q[b'] = 0` for
  `b' > b`, the answer bit is `acc_b[u]`.
  - Replacements of `m_b[u]` by `0`, `1`, `q[b]`, `¬q[b]`, `read_b[u]` or `¬read_b[u]` are each refuted by choosing
    `q[b]` and `row_b[u]`, with `acc_{b−1}[u] = 0` (`q[b'] = 0` for `b' < b`).
  - The XOR is refuted as in `Q_t`.
  - The distinctness argument is also as in `Q_t`.
- **Query.**
  - **`q_2[v] = s_v ⊕ e_v`.**
    - By `0` or `1`: choose `s_v`.
    - By `s_v` or `¬s_v`: take `b = v` or `b ≠ v`.
    - By `e_v` or `¬e_v`: choose `s_v = 1` or `s_v = 0`.
    - It is the only wire that depends on coin `s_v` and on `b`, so it equals no other wire.
  - **Partial decoder** (`build_pdec(bits, N)`, valid inputs `v < N`). The claim is proved by induction on `λ`,
    for every `N` with `2^{λ−1} < N ≤ 2^λ`.

    **Claim.** In the circuit of `build_pdec(bits, N)` with outputs `e_0, …, e_{N−1}`:
    - (P1) every gate's replacement by `0`, `1`, `a`, `¬a`, `b` or `¬b` changes some `e_v` on some valid input;
    - (P2) the gate wires, as functions on the valid inputs, are pairwise distinct and pairwise non-complementary,
      and none equals an input literal or a constant;
    - (P3) every gate wire is 1 on at least one valid input and 0 on at least two valid inputs.

    For `λ = 1` there are no gates. For `λ ≥ 2` the gates are the (iii)-gates and the gates of the two
    sub-decoders: the full low decoder (valid inputs: all `2^lo` values) and the high decoder (valid inputs
    `[0, H)`).

    - **Restriction is surjective.** Every low value occurs under high value 0, because `H ≥ 2`. Every high value
      `h < H` occurs with low value 0.

    - **(P1) for a (iii)-gate `e_v = hı(h) ∧ ℓo(l)`.**
      - By `0`: input `v`.
      - By `1`, `¬hı(h)` or `¬ℓo(l)`: refuted at input `v` (1 against 0), or at a valid input `≠ v` where the
        replacement is 1. These exist because `N ≥ 3`, and every high and low value occurs.
      - By `hı(h)`: needs a valid input with high value `h` and low value `≠ l`. If `h < H − 1`, all `2^lo ≥ 2` low
        values are valid. If `h = H − 1`, then `c ≥ 2`, because case (i) is excluded.
      - By `ℓo(l)`: needs a valid input with low value `l` and high value `≠ h`. Low value `l` is valid under every
        `h' < H − 1`, and under `H − 1` iff `l < c`. If `H ≥ 3` there are at least two such `h'`. If `H = 2`, case
        (ii) being excluded means `h = 1` or `l < c`, and then both `h' = 0` and `h' = 1` are valid with `l`.

      Each change is visible at the output `e_v`.

    - **(P1) for a sub-decoder gate.** By induction, the replacement changes some sub-output on some valid
      sub-input.
      - *Low:* the output `ℓo(l)` changes at low value `l*`. Take `v = l` (high value 0, valid). Its `e_v` is
        `hı(0) ∧ ℓo(l)` or, under (ii), `ℓo(l)` itself. At the valid full input `(0, l*)`, `hı(0) = 1`, so `e_v`
        changes.
      - *High:* the output `hı(h)` changes at high value `h* < H`. Take `v = h·2^lo` (low value 0, valid under
        every high value). Its `e_v` is `hı(h) ∧ ℓo(0)` or, under (i), `hı(h)` itself. At the valid full input
        `(h*, 0)`, `ℓo(0) = 1`, so `e_v` changes.

    - **(P3).** A (iii)-gate is 1 only at `v`, and `N ≥ 3`. For sub-decoder gates (P3) holds by induction, since
      restriction is surjective.

    - **(P2).**
      - **Between (iii)-gates.** `e_v` is 1 exactly on `{v}`. A different (iii)-gate is 1 on a different
        singleton.
      - **Against one sub-decoder.** A wire of the low sub-decoder depends only on the low bits. If it equalled
        `e_v` on the valid inputs, the low value `l` would determine the valid input, which is exactly case (ii):
        such outputs are not gates. Symmetrically, a high wire equal to `e_v` forces case (i).
      - **Complements.** By (P3), a gate wire is 0 on at least two valid inputs, so its complement is 1 on at least
        two valid inputs and is no singleton `{v}`.
      - **Low against high.** A low wire and a high wire depend on disjoint bit sets. On the valid product
        `[0, H − 1) × [0, 2^lo)`, which has `H − 1 ≥ 1` rows and `2^lo ≥ 2` columns, a function of the columns
        only equals a function of the rows only, or its complement, only if both are constant there. They are not:
        - a low wire is non-constant on any one row, since every row contains all low values and (P3) holds for
          the low decoder;
        - if `H − 1 = 1`, a high wire is constant on the product, so take the other row `H − 1` as well, where
          `c ≥ 1` columns are valid; by (P3) for the high decoder (on values `{0, 1}`) the high wire differs
          between the two rows, while a low wire matching it would have to be constant on the columns `< c`.
      - **Against input literals.** An input literal is 1 on a union of full fibres over the other bits. Matching a
        (iii)-gate's singleton would force case (i) or (ii) again.
      - **Within each sub-decoder.** By induction.

    In the query circuit each `e_v` feeds `q_2[v] = s_v ⊕ e_v` with a fresh coin, so `q_2[v]` changes exactly when
    `e_v` does. No decoder wire equals a coin wire, or its negation.

    `costs.py` re-checks (P1) and (P2) mechanically, on every valid input, for every `N ≤ 256`, for
    `N ∈ {1000, 1025, 2049, 4097}` and for all 21 listed `K1`.
- **Reconstruction.**
  - **Row XOR `y_u = a_{1,u} ⊕ a_{2,u}`.** Take `a = u`, so the output is `y_u = row_b[u]`.
    - By `0` or `1`: choose `row_b[u]`.
    - By `a_{1,u}`: take coins `s` with `T_g = ∅` for every group in `Q_t` (`s = 0` in P), so `a_{1,u} = 0`, and
      `row_b[u] = 1`.
    - By `a_{2,u}`: take `s` selecting, in a group other than `g_b` (in P, a row other than `b`), exactly one row,
      and a database where that row has bit `u` equal to 1. Then `a_{1,u} = 1`, so
      `a_{2,u} = a_{1,u} ⊕ row_b[u] ≠ row_b[u]`, and the output changes.
    - By `¬a_{1,u}`: with `a_{1,u} = 0` as above, `¬a_{1,u} = 1`, so the output changes when `row_b[u] = 0`.
    - By `¬a_{2,u}`: with `a_{1,u} = 0`, `a_{2,u} = row_b[u]`, so `¬a_{2,u} ≠ row_b[u]`.
    - Distinctness: a database in which only `row_b[u] = 1`, with coins `s = 0`, sets `y_u = 1` and every other
      `y_{u'} = 0`. So `y_u` differs from every other row wire, and from the selector wires by the support argument
      below.
  - **Selector gates.** Fix the row index `b`. As the database varies, `y = row_b` takes every value in `{0,1}^w`,
    and the selector index `a` is free in `[0, w)`. Write `a = r·256 + l`, and let `e_u` here denote the row with a
    single 1 at position `u`. "The output is `z_r`" uses Lemma 2's path argument: if `r` lies in the group of a MUX,
    every MUX above it routes that MUX's output to the output.
    - *Run AND `T = T_{r,v} = L_v ∧ y_u`* (`u = r·256 + v`). Take `a = u`.
      - With `y = e_u` the output is `T = 1`. Replacing `T` by `0`, by `¬L_v` (= 0) or by `¬y_u` (= 0) gives 0.
      - With `y = 0` the output is `T = 0`. Replacing `T` by `1`, or by `L_v` (= 1), gives 1.
      - By `y_u`: take `a = r·256 + v'` with `v' ≠ v`, and `y = e_u`. The true output is 0, but with `T` replaced
        by `y_u = 1`, `z_r = 1`.
    - *Run OR `A_k = A_{k−1} ∨ T_{r,k}`* (in run `r`, `k ≥ 1`). Take `a = r·256 + l` with `l ≤ k`, and
      `y ∈ {0, e_a}`. All other terms of run `r` are 0, so `A_k = y_a` and the output is `A_k`.
      - By `0`: `y = e_a`. By `1`: `y = 0`.
      - By `A_{k−1}`: `l = k`, `y = e_a`. By `¬A_{k−1}`: `l = k`, `y = 0`.
      - By `T_{r,k}`: `l = k − 1`, `y = e_a`. By `¬T_{r,k}`: `l = k`, `y = e_a`.
    - *MUX gates* `d = u ⊕ v`, `e = s ∧ d`, `o = u ⊕ e` of a MUX at level `k` with select wire `s` (bit `k` of `r`).
      Its left input `u` is a group `G_u` of `2^k` runs, and its right input `v` is the next group `G_v`. All groups
      are complete, since `R = 128 = 2^7`.
      - For an index with `r ∈ G_v` (so `s = 1`), the lower bits of `r` select run `r − 2^k ∈ G_u` in the left
        subtree. So `u = y_{a − 2^{k+8}}` and `v = y_a`, both can be set freely, and the output is `o`.
      - **`o`.** By `0` or `1`: choose `y_a`. By `u`: `y_a = 1`, `u = 0`. By `¬u`: take `r ∈ G_u` (then `s = 0` and
        `o = u ≠ ¬u`). By `e`: `r ∈ G_u`, `y_a = 1`. By `¬e`: `r ∈ G_u`, `y_a = 0`.
      - **`e`.** With `r ∈ G_v`, `e = u ⊕ v` and `o = u ⊕ e`.
        - By `0`: `u ≠ v`. By `1`: `u = v`. By `s` (= 1): `u = v`. By `¬s` (= 0): `u ≠ v`. By `¬d`: any.
        - By `d`: take an index in run `r' = r_v − 2^k ∈ G_u` with `l = 0`, where `r_v ∈ G_v`. Then `s = 0`,
          `e = 0`, the right subtree selects position `r_v·256`, so `v = y_{r_v·256}` and `u = y_a`. Set `u = 1`,
          `v = 0`: then `d = 1`, and replacing `e` by `d` turns `o` from 1 into 0.
      - **`d`.** With `r ∈ G_v`, `o = v`.
        - By `0`: `u ≠ v`. By `1`: `u = v`.
        - By `u`: `u = v = 1`. By `¬u`: `u = v = 0`. By `v`: `u = v = 1`. By `¬v`: `u = v = 0`.
    - *Decoder gates* (the full decoder `build_decoder` on the 8 low bits of `a`). Each decoder gate is `g = P ∧ Q`,
      where `P` and `Q` are minterm literals over two disjoint sets of the low bits, each taking both values. Since
      `P` and `Q` are independent functions of `l`:
      - there is an `l` with `g = 1` (against `0`, `¬P`, `¬Q`);
      - one with `P = 0` (against `1`);
      - one with `P = 1, Q = 0` (against `P`);
      - one with `P = 0, Q = 1` (against `Q`).

      Fix `r = 0`, and a top minterm `L_v` that depends on `g` through a chain of decoder gates. Set the bits of `l`
      outside `g`'s set so that every other factor on that chain is 1; then `L_v = g` on these `l`. With `y = e_v`
      the output is `z_0 = L_v(l)`, so any change of `g` at such an `l` changes the output.
    - *Distinctness.* For a wire `g`, let `supp(g)` be the set of positions of `y` on which it depends.
      - Decoder gates and index literals have empty support.
      - `T_{r,v}` has support `{r·256 + v}`.
      - The OR node `A_{r,k}` has as support the first `k + 1` positions of run `r`.
      - A MUX gate covering groups `G_u, G_v` has as support every position of `G_u ∪ G_v`.

      Wires with different supports are different functions. The remaining cases:
      - **(1) Decoder wires.** Two decoder minterms differ at some `l`, and a minterm over at least two bits
        differs from every single index literal and its negation.
      - **(2) Support `{u}`.** The only other wire with support `{u}` is the row wire `y_u`, and `T_{r,v} ≠ y_u`
        when `l ≠ v`.
      - **(3) OR nodes.** No other wire has the support of an OR node: those of one run are nested and distinct,
        and every MUX support is a union of whole runs.
      - **(4) One MUX.** The gates `d`, `e`, `o` of one MUX share a support that no other MUX has. They are
        distinct functions: for an index in `G_u`, `e = 0`, `o = u` and `d = u ⊕ v`.
      - **(5) Negations.** With `y = 0` every gate with nonempty support is 0 for every index, so none is the
        negation of another wire with nonempty support. An empty-support wire is not the negation of a
        data-dependent wire, and case (1) covers negations among empty-support wires.
      - **Row XORs.** The row XORs `y_u` have support `{u}` and are covered by (2) and (5).

`costs.py` re-checks kind 3 mechanically:
- the replacements `0`, `1`, `a`, `¬a`, `b`, `¬b`, and equality with every reachable or input wire that is not a
  descendant, together with negations;
- on every valid input of every query circuit of `QUERY_CASES`;
- on every valid input of every partial decoder of `PDEC_CASES` and of all 21 listed `K1`;
- on every valid input of the reconstruction circuit at `(K1, w, λ_s) = (2, 8, 2)`;
- on structured witness executions of the reconstruction circuit at `(w, λ) = (16, 2)`, `(32, 3)`, `(64, 3)`,
  `(128, 4)`, `(256, 4)`, `(512, 5)` and `(512, 8)`. A refutation on a subset of the valid executions is a
  refutation.

## 6. Native points (rules §5)

Each listed point has `n0 ≥ 10^9`, so its only candidate at `n = 10^9` is its pad (rules §5.1). All costs below are
exact. The columns `S`, `W`, `C`, `L` and `P` are the scored costs.

| id | parameters | `n0` | `S` | `W` | `C` | `L` | `P` | `G_A` |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `sqrt_K30518` | K1 = 30518 | 1,000,013,824 | 1,000,013,824 | 3,000,008,704 | 63,286 | 160,357 | 1,000,013,824 | 1,999,994,880 |
| `bim_t2_G15259` | t = 2, G = 15259 | 1,000,013,824 | 2,000,027,648 | 999,981,056 | 63,286 | 160,357 | 2,500,034,560 | 499,974,144 |
| `bim_t3_G10173` | t = 3, G = 10173 | 1,000,046,592 | 2,666,790,912 | 666,664,960 | 63,287 | 160,359 | 4,000,186,368 | 333,316,096 |
| `bim_t4_G7630` | t = 4, G = 7630 | 1,000,079,360 | 4,000,317,440 | 500,006,912 | 63,288 | 160,361 | 6,750,535,680 | 249,987,072 |
| `bim_t5_G6104` | t = 5, G = 6104 | 1,000,079,360 | 6,400,507,904 | 399,998,976 | 63,288 | 160,361 | 11,600,920,576 | 199,983,104 |
| `bim_t6_G5087` | t = 6, G = 5087 | 1,000,144,896 | 10,668,212,224 | 333,348,864 | 63,290 | 160,365 | 20,169,588,736 | 166,658,048 |
| `bim_t7_G4360` | t = 7, G = 4360 | 1,000,079,360 | 18,287,165,440 | 285,704,192 | 63,288 | 160,361 | 35,431,383,040 | 142,835,712 |
| `bim_t8_G3815` | t = 8, G = 3815 | 1,000,079,360 | 32,002,539,520 | 249,987,072 | 63,288 | 160,361 | 62,879,989,760 | 124,977,152 |
| `bim_t9_G3391` | t = 9, G = 3391 | 1,000,046,592 | 56,891,539,456 | 222,199,808 | 63,287 | 160,359 | 112,671,916,032 | 111,083,520 |
| `bim_t10_G3052` | t = 10, G = 3052 | 1,000,079,360 | 102,408,126,464 | 199,983,104 | 63,288 | 160,361 | 203,716,165,632 | 99,975,168 |
| `bim_t11_G2775` | t = 11, G = 2775 | 1,000,243,200 | 186,227,097,600 | 181,829,632 | 63,293 | 160,371 | 371,363,020,800 | 90,898,432 |
| `bim_t12_G2544` | t = 12, G = 2544 | 1,000,341,504 | 341,449,900,032 | 166,690,816 | 63,296 | 160,377 | 681,816,096,768 | 83,329,024 |
| `bim_t13_G2348` | t = 13, G = 2348 | 1,000,210,432 | 630,286,450,688 | 153,845,760 | 63,292 | 160,369 | 1,259,495,751,680 | 76,906,496 |
| `bim_t14_G2180` | t = 14, G = 2180 | 1,000,079,360 | 1,170,378,588,160 | 142,835,712 | 63,288 | 160,361 | 2,339,685,662,720 | 71,401,472 |
| `bim_t15_G2035` | t = 15, G = 2035 | 1,000,243,200 | 2,185,064,611,840 | 133,332,992 | 63,293 | 160,371 | 4,369,062,297,600 | 66,650,112 |
| `bim_t16_G1908` | t = 16, G = 1908 | 1,000,341,504 | 4,097,398,800,384 | 125,009,920 | 63,296 | 160,377 | 8,193,734,737,920 | 62,488,576 |
| `bim_t17_G1796` | t = 17, G = 1796 | 1,000,472,576 | 7,713,761,263,616 | 117,669,888 | 63,300 | 160,385 | 15,426,463,203,328 | 58,818,560 |
| `bim_t18_G1696` | t = 18, G = 1696 | 1,000,341,504 | 14,568,529,068,032 | 111,116,288 | 63,296 | 160,377 | 29,136,002,220,032 | 55,541,760 |
| `bim_t19_G1607` | t = 19, G = 1607 | 1,000,505,344 | 27,608,049,778,688 | 105,283,584 | 63,301 | 160,387 | 55,215,046,393,856 | 52,625,408 |
| `bim_t20_G1526` | t = 20, G = 1526 | 1,000,079,360 | 52,432,960,749,568 | 99,975,168 | 63,288 | 160,361 | 104,864,871,415,808 | 49,971,200 |
| `bim_t21_G1454` | t = 21, G = 1454 | 1,000,538,112 | 99,918,119,174,144 | 95,256,576 | 63,302 | 160,389 | 199,835,190,165,504 | 47,611,904 |

Pads do not change these values at `n = 10^9` (rules §5.1). The `S` column ranges from `1.0·10^9` to
`9.99·10^13 ≤ 10^14`, within the limits of rules §4.3.

**Headline point** (the declared `depir_point` check): `bim_t2_G15259`, with
`(W, S, C, L, P) = (999,981,056, 2,000,027,648, 63,286, 160,357, 2,500,034,560)`.
- `W = 32768·15,259 + 15,258·32768 = 30,517·32768`.
- `S = 15,259·4·32768`.
- `C = 30,518 + 32,768`.
- `L = G_Q + G_R = 61,496 + 98,861`, with `G_Q = 30,518 + PDec(15, 30,518) = 30,518 + 30,978`.
- `P = S + 15,259·32768·1`.

## 7. Cost script and tests

`costs.py` (standard library only) has three modes.

**`size`** emits the 21 native points of §6 from the closed forms (`p_point`, `q_point`).

**`listed_circuits`** works through all 21 listed `K1` values. For each it:
- builds the query circuit and checks that its gate count is `G_Q`;
- checks the partial decoder on every valid input `b < K1`, and that its gate count is `PDec(λ_b, K1)`;
- runs the removable-gate scan on the partial decoder (not on the whole query circuit, whose XOR layer is argued
  in §5).

It also builds the reconstruction circuit at `w = 32768`, `λ_s = 8` and checks that its gate count is
`G_R = 98,861`.

**`small_case_test`** runs these checks with the same builders at small block widths `w` (the schemes are stated
for any power of two `w`; the theorem uses `w = 32768`):
1. **Partial decoders.** All `N = 2, …, 256` and `N = 1000, 1025, 2049, 4097`, on every valid input. This includes
   every case (i)/(ii) combination. Each check covers the values, the count `PDec`, and the removable-gate scan.
2. **Query circuits.** `K1 = 2, …, 9` at `w = 8`, and `K1 = 2, 3, 5` at `w = 16`. Each runs on every valid index
   `i < K1·w` and every coin string `s ∈ {0,1}^{K1}`, checking `q_1 = s`, `q_2 = s ⊕ e_b`, the count `G_Q`, and the
   removable-gate scan.
3. **Reconstruction.** At `(K1, w, λ) = (2, 8, 2)` the circuit runs on every valid index and every pair of answers,
   with the count and the removable-gate scan. At `(2, 16, 2)`, `(3, 16, 3)`, `(2, 32, 2)`, `(2, 32, 4)` and
   `(2, 64, 3)` it runs on every valid index against unit, zero, all-ones and pseudo-random answer pairs, with the
   count. At `(w, λ) = (16, 2)`, `(32, 3)`, `(64, 3)`, `(128, 4)`, `(256, 4)`, `(512, 5)` and `(512, 8)` it runs on
   structured witness executions for every `a`, with the scan (`reconstruct_witness_test`).
4. **Whole protocol.** Schemes `Q_t` with `(t, G) = (2,2), (2,3), (3,2), (3,3), (4,2)` at `w = 8`, and P with
   `K1 = 2, 5` at `w = 8` and `K1 = 3` at `w = 16`. Each case:
   - builds the preprocessing circuit (count `G_P`, length `S`) and the answer circuit (count `G_A`);
   - reads at the stated addresses and checks that the `G` addresses are distinct;
   - runs the query and reconstruction circuits;
   - covers every index, every coin string, and the databases `0`, `1^{n0}`, every unit vector and 4 pseudo-random
     databases.

   The output is always `x_i`. This is 4,454,528 executions in total.

## 8. Relation to published work

- **Plain square-root scheme (P).** This is the two-server XOR scheme of Chor, Goldreich, Kushilevitz and Sudan
  (*Private Information Retrieval*, FOCS 1995 / J. ACM 1998) in its square-root form: subsets of rows, with each
  server returning the XOR of the selected rows.
- **Scheme `Q_t`.** This is the preprocessing idea of Beimel, Ishai and Malkin (*Reducing the Servers' Computation
  in Private Information Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004). The servers store
  the XOR of every subset of every group of `t` rows, so each group costs one read instead of `t` AND/XOR row
  operations. Here this gives `S_j = G·2^t·w` and `W = (2G − 1)·w` with `G = K1/t` (§0).
- **What this submission adds.** The exact concrete costing in the challenge's model:
  - the 4 KiB row layout, in which a group subset sum is one aligned block addressed by the raw query bits (no
    address gates);
  - the zero-gate query fan-out `q_1 = s`;
  - an exact partial decoder for the non-power-of-two row count;
  - the reuse of the split-download selector.

  It gives 21 points with communication `C` between 63,286 and 63,302 bits and client work `L` between 160,357 and
  160,389 gates, at storage `S` from 1,000,013,824 to 99,918,119,174,144 bits (exact values in §6). On the existing
  board, the points with `C` below 10,000 bits have `W` above 5·10^9 (cube and group-triple schemes), and the
  finite-difference and split-download points have `C` equal to `W`. The new family has `W` from 3,000,008,704 down
  to 95,256,576.

No asymptotic claims are made. All counts are exact (closed forms and the recursions `Dec` and `PDec`).
