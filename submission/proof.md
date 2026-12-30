# Square-root PIR with a shared zero block (4 KiB rows): 3 points with C between 63,286 and 63,287 bits

Notation:
- `w = 32768` is the block width (rules §3). A *row* is `w` consecutive database bits.
- `⌈·⌉` and `⌊·⌋` are ceiling and floor.
- `ℓ = ⌈log₂ n0⌉` is the number of index wires.
- A *literal* is a wire or its negation.
- `[P]` is 1 if `P` holds and 0 otherwise.
- `e_b ∈ {0,1}^{K1}` is the `b`-th unit vector.
- `bit_j(v)` is bit `j` of the integer `v`, and `pop(v)` is the number of 1 bits of `v`.

All circuits are built by the folding/merging builder `costs.Circuit`, with the semantics of
`checkers/reference_circuits.py`. All counts are exact expressions: closed forms, the explicit finite sum
`Σ_g c_t(g)` of §0, and the explicit recursions `Dec` and `PDec` of §0. Their circuits are also built and tested (§7).

## 0. The theorem

Fix integers `t ≥ 1` and `G ≥ 2`. Put `K1 = G·t`, `n0 = K1·w`, `λ_b = ⌈log₂ K1⌉ = ℓ − 15` and `λ_s = 8`. Scheme
`Z_t` is a two-server PIR scheme for `n0`-bit databases. It is perfectly correct and perfectly private
(`ε_c = ε_p = 0`). Both servers are identical, with exactly these per-server quantities:

| quantity | scheme `Z_t` (`t ≥ 1`, `G ≥ 2`) |
|---|---|
| `S_j` | `(1 + (2^t − 1)·G)·w` |
| `R_j = B_j` | `G` (`B_j` as the worst case, attained at `q_j = 1^{K1}`) |
| `U_j` | `G·w` (worst case, attained at `q_j = 1^{K1}`) |
| `G_A,j` | `(G − 1)·w + Σ_{g<G} c_t(g)` |
| `G_P,j` | `G·w·(2^t − t − 1)` |
| `C_q,j` | `K1 = G·t` |
| `C_a,j` | `w` |

Here `c_t(g)` is the number of address gates of group `g`:
- `c_t(g) = 0` if `t = 1` or `g = 0`;
- otherwise `c_t(g) = (t − 1) + pop(g mod 2^t) + nb_t(g)`, where `nb_t(g) = 1` if some `j ≥ t` has
  `bit_{j−t}(g) = 0` and `bit_j(g) = 1`, and `nb_t(g) = 0` otherwise.

The client costs are

    G_Q = K1 + PDec(λ_b, K1),
    G_R = w + Dec(λ_s) + 2^{15−λ_s}·(2^{λ_s+1} − 1) + 3·(2^{15−λ_s} − 1) = 32,768 + 304 + 65,408 + 381 = 98,861,

where `Dec` and `PDec` are given exactly by these recursions:
- `Dec(1) = 0` and `Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)` for `k ≥ 2`.
- For `2^{λ−1} < N ≤ 2^λ`: `PDec(1, 2) = 0`. For `λ ≥ 2`, put `lo = ⌈λ/2⌉`, `hi = ⌊λ/2⌋`, `H = ⌈N/2^lo⌉` and
  `c = N − (H − 1)·2^lo`. Then

      PDec(λ, N) = N − [c = 1] − [H = 2]·(2^lo − c) + PDec(hi, H) + PDec(lo, 2^lo).

`PDec(k, 2^k) = Dec(k)`.

**Listed instances:** `Z_t` for `t = 1, 2, 3` with `G = ⌈10^9/(t·w)⌉`. All three have `10^9 ≤ n0 < 1.00005·10^9`
(§6). `costs.py` evaluates exactly these expressions (`z_point`, `z_addr_count`).

The scored costs of every point follow from rules §4.2:

    W = w·R_j + G_A,j = (2G − 1)·w + Σ_g c_t(g),   S = S_j,   C = G·t + w,   L = G_Q + G_R,   P = S_j + G_P,j.

## 1. The scheme

**Layout of the database.** `x ∈ {0,1}^{n0}` is cut into `K1` rows, `row_b = x[b·w, (b+1)·w)`. The index splits by
wiring as `i = b·w + a`:
- `a = i mod w` is the low 15 index wires;
- `b = ⌊i/w⌋ < K1` is the high `ℓ − 15 = λ_b` wires.

Since `n0 = K1·w` with `w = 2^15`, `ℓ = 15 + ⌈log₂ K1⌉`.

**Groups and subset sums.** Row `b = g·t + j` (`0 ≤ j < t`) is position `j` of group `g ∈ [0, G)`. A subset `T` of
the positions is read as the `t`-bit integer `Σ_{j∈T} 2^j`. Define the **group subset sums**

    X_g(T) = ⊕_{j ∈ T} row_{g·t+j}        (a w-bit row; X_g(∅) = 0^w),

and note that `X_g(T) ⊕ X_g(T') = X_g(T △ T')`, where `△` is symmetric difference, i.e. bitwise XOR of the integers.

**Storage (both servers).** `DS_j` consists of `1 + (2^t − 1)·G` aligned blocks:
- block 0 is the **zero block** `0^w`;
- for every group `g` and every non-empty `T` (`1 ≤ T < 2^t`), block `(2^t − 1)·g + T` holds `X_g(T)`.

These block numbers are pairwise distinct and fill `[1, (2^t − 1)G]` exactly. So `S_j = (1 + (2^t − 1)G)·w`. The
empty-subset sums `X_g(∅) = 0^w` are not stored per group. All groups share the single zero block, which plays the
role of every `X_g(∅)`.

**Query.** The client draws coins `s ∈ {0,1}^{K1}` and sends `q_1 = s` and `q_2 = s ⊕ e_b`. Server `j` reads the
query bits `q_j[g·t], …, q_j[g·t + t − 1]` as the integer `T_g`.

**Answer.** Server `j` performs one read per group `g`, at the address

    addr_g(T_g) = 0 if T_g = 0,   and   (2^t − 1)·g + T_g if T_g ≠ 0,

so the read returns `X_g(T_g)` in both cases. It returns `a_j = ⊕_g X_g(T_g)` (`w` bits). The address is a constant
base plus a computed offset (rules §3), built by the address subcircuit of §4.2.

**Reconstruction.** The client computes `y = a_1 ⊕ a_2` and outputs `y_a`.

For `t = 1` the groups are single rows. Then `X_b({0}) = row_b`, and read `b` fetches `row_b` when `q_j[b] = 1` and
the zero block when `q_j[b] = 0`, so `a_j = ⊕_b q_j[b]·row_b`. This is the plain square-root scheme, but with each
AND of a query bit and a row replaced by redirecting the read.

## 2. Correctness

**Lemma 1.** For every database, every index `i = b·w + a < n0` and every coin string `s`, `a_1 ⊕ a_2 = row_b`. So
the output `y_a = x_i` with probability 1: `ε_c = 0`, declared `kc = "perfect"`.

*Proof.* By §4.2, read `g` of server `j` returns `X_g(T_g^{(j)})`: the zero block when `T_g = 0`, otherwise block
`(2^t − 1)g + T_g`. `q_1` and `q_2` agree outside bit `b`, so `T_g^{(1)} = T_g^{(2)}` for every group `g ≠ g_b`, and
`T_{g_b}^{(1)} △ T_{g_b}^{(2)} = {j_b}`, where `b = g_b·t + j_b`. By linearity,
`a_1 ⊕ a_2 = ⊕_g X_g(T_g^{(1)} △ T_g^{(2)}) = X_{g_b}({j_b}) = row_b`. ∎

## 3. Privacy

Server `j`'s view is `DS_j`, the query `q_j`, the blocks it reads and its answer. The addresses read and the answer
are fixed functions of `(DS_j, q_j)`.
- `q_1 = s` is uniform on `{0,1}^{K1}` for every index.
- `q_2 = s ⊕ e_b` is uniform for every index, since `s ↦ s ⊕ e_b` is a bijection.

So for every database and every two indices, each server's view has the same distribution: statistical distance 0,
`ε_p = 0`, declared `kp = "perfect"`. The coins are `K1` independent uniform bits, used as they are.

## 4. Circuits and exact counts

### 4.1 Preprocessing: `S_j`, `G_P,j`

`costs.build_preprocess_z`. The zero block is constant: `w` stored constants and no gate. For every group `g` and
bit position `u < w`:
- `X_g({j})[u] = x[(g·t + j)·w + u]` is a wire, so no gate;
- for `|T| ≥ 2`, `X_g(T)[u] = X_g(T ∖ {max T})[u] ⊕ row_{g·t + max T}[u]` is one XOR gate. For `|T| = 2` the first
  operand is a wire, `X_g({j})[u]`.

So `G_P,j = G·w·(2^t − t − 1)`. These XOR gates compute pairwise distinct linear forms of `x`, each on at least two
variables. No two coincide, none is constant, and none equals an input wire or the negation of another wire, so
nothing folds or merges. Every gate is a stored output. Storing writes `S_j = (1 + (2^t − 1)G)·w` bits, so
`P = S_j + G_P,j`.

### 4.2 Answer: `R_j`, `B_j`, `U_j`, `G_A,j`

`costs.build_answer_z`. The answer circuit has `G` read nodes and two kinds of gates.

**Address subcircuit of group `g`** (`costs.build_addr`). Its inputs are the group's query wires `T_0, …, T_{t−1}`.
- **`t = 1`.** The base is 0. The offset is the wire `T_0` at every position `j` with `bit_j(g + 1) = 1`, and the
  constant 0 elsewhere. So the offset is `T_0·(g + 1)`: the address is `g + 1 = (2^1 − 1)g + 1` if `T_0 = 1`, and 0
  if `T_0 = 0`. This uses no gate, so `c_1(g) = 0`.
- **`t ≥ 2`, `g = 0`.** The base is 0 and the offset is `T` itself. The address is `T`, which is 0 for `T = 0` and
  `(2^t − 1)·0 + T` otherwise. No gate: `c_t(0) = 0`.
- **`t ≥ 2`, `g ≥ 1`.** The base is the constant `−g`, and the offset is `off = 2^t·g + T` if `T ≠ 0` and
  `off = g` if `T = 0`. So the address `−g + off` is `(2^t − 1)g + T` for `T ≠ 0`, and 0 for `T = 0`. With
  `nz = T_0 ∨ T_1 ∨ … ∨ T_{t−1}` (a chain of `t − 1` OR gates), bit `j` of `off` is:
  - `j < t`: `bit_j(2^t g + T) = T_j` and `bit_j(g)`. If `bit_j(g) = 0` it is the wire `T_j`. If `bit_j(g) = 1` it
    is one gate, `T_j ∨ ¬nz`: this is `T_j` when `T ≠ 0`, and 1 when `T = 0`, since then `T_j = 0`;
  - `j ≥ t`: `bit_j(2^t g + T) = bit_{j−t}(g)` and `bit_j(g)`, both constants. If they are equal, the bit is that
    constant. If they are `(1, 0)`, it is the wire `nz`. If they are `(0, 1)`, it is the wire `¬nz`, which is one
    NOT gate shared by all such positions of the group.

  The offset width is the bit length of `2^t g + 2^t − 1`. The gates are the `t − 1` ORs of `nz`, one gate per
  1-bit of `g mod 2^t`, and at most one NOT. So `c_t(g) = (t − 1) + pop(g mod 2^t) + nb_t(g)`.
  - **`nz` is used.** `g ≥ 1` implies `2^t g ≠ g`, so some bit `j` has `bit_j(2^t g) ≠ bit_j(g)`. Then either
    `j < t` with `bit_j(g) = 1`, or `j ≥ t` with a `(1, 0)` or `(0, 1)` pattern. Both use `nz`.
  - **No folding or merging.** The gates of one group have distinct functions of `T`, and none equals an input
    wire (each `T_j ∨ ¬nz` is 1 at `T = 0`, where every `T_k` is 0; each OR of the chain is a function of at least
    two inputs). The `T_j ∨ ¬nz` take
    different `T_j`, the ORs of the chain are distinct prefixes, and the NOT is the only gate equal to `¬nz`.
    Different groups have disjoint inputs. No gate has a constant input or two equal inputs.

**Legality (rules §3).** The offset of each read is a vector of wires. Its entries are query wires, constant wires,
the gates above, or copies of one wire (fan-out and constants are free). On every execution it holds the unsigned
binary value stated above with no further decoding. The constant base is added to it, and the sum never leaves
`[0, S_j/w)`: for `g ≥ 1` the offset is at least `g`, so `−g + off ≥ 0`.

**Reads.**
- Read `g` has the base and offset above. Its address is `addr_g(T_g)`, which lies in
  `[0, (2^t − 1)G] = [0, S_j/w)` on every execution.
- The non-zero addresses of different groups lie in the disjoint ranges `[(2^t−1)g + 1, (2^t−1)(g + 1)]`. Reads of
  groups with `T_g = 0` all address the zero block. These coincide only on some executions, so they are adaptive
  coincidences and not static duplicates (rules §5 kind 4).
- The worst case of the number of distinct blocks is attained when every `T_g ≠ 0`, for example on `q_1 = 1^{K1}`.
  Then all `G` addresses are distinct, so `B_j = G = R_j`.

**XOR chain.** `acc_0 = read_0` and `acc_g = acc_{g−1} ⊕ read_g` bitwise, for `g = 1, …, G − 1`: `(G − 1)·w` XOR
gates. Their inputs are read output wires and earlier chain wires, which are all distinct, so nothing folds or merges.
The total is `G_A,j = (G − 1)·w + Σ_g c_t(g)`.

**Bits used.** Every output wire of every read feeds an XOR gate (`G ≥ 2`). On an execution with every `T_g ≠ 0`,
the `G` reads cover `G·w` distinct positions below `S_j`. On any execution at most `G` distinct blocks are read. So
`U_j = G·w`, as a worst case.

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

So `G_Q = K1 + PDec(λ_b, K1)`. At the listed `K1` values `PDec(λ_b, K1)` is 30,978 (`K1 = 30,518`) or 30,979 (`K1 = 30,519`).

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
- **Records.** Block `(2^t − 1)g + T` (`T ≠ 0`) is read whenever `T_g = T`. That happens on some execution for every
  `T`, because `q_1 = s` takes every value. All `w` of its output wires feed an XOR gate of the answer (`G ≥ 2`).
- **Zero block.** It is read by group `g` whenever `T_g = 0`, for example on `q_1 = 0^{K1}`, and its `w` output wires
  then feed XOR gates. It holds the empty-subset sum `X_g(∅)` that the linear layout requires, so that
  `X_g(T) ⊕ X_g(T') = X_g(T △ T')`. One copy serves all groups.
- There are no alignment gaps, headers or unused tails: every block is a full row.

**Kind 2 (messages).**
- **Queries.**
  - Every query bit is used as an input of its group's address subcircuit. Changing it changes the integer `T_g`,
    and hence the block read, because `addr_g` is injective in `T_g`. The two blocks hold different linear forms of
    the database, so the answer changes for some database.
  - No two query bits are equal on every execution. The bits of `q_1` are independent coins. For `v ≠ v'`, take
    `s_v = s_{v'}` and the index with `b = v`: then `q_2[v] = s_v ⊕ 1 ≠ s_{v'} = q_2[v']`. The same execution with
    `s_v ≠ s_{v'}` separates `q_2[v]` from `¬q_2[v']`. Each bit is also non-constant.
- **Answers.**
  - Every answer bit `a_j[u]` is used: it feeds `y_u`, which is selected when `a = u`.
  - Two answer bits `a_j[u]` and `a_j[u']` are different linear forms of the database (positions `u ≠ u'` of the
    rows), so they are not equal on every execution.

**Kind 3 (gates and reads).** For every gate, each replacement by `0`, `1`, `a`, `¬a`, `b`, `¬b` (`a`, `b` its
inputs) changes some output on some valid execution. No gate equals another non-descendant wire, or its negation, on
every valid execution, except the NOT gates of the address subcircuits. Each of those feeds only read addresses,
which rules §5 kind 3 exempts. No other NOT gate occurs. Every read feeds gates.
- **Preprocessing.** Each XOR gate is a stored output, so it is an output itself. `X_g(T)[u]` is a distinct
  non-constant linear form, and each replacement changes it for a suitable database: by a constant, take a database
  where it differs; by an input or its negation, take a database where the other input of the XOR is 1, or 0.
- **Answer, XOR chain.** Take the gate `acc_g[u] = acc_{g−1}[u] ⊕ read_g[u]`.
  - The answer bit `a_j[u]` equals `acc_g[u] ⊕ (⊕_{g' > g} read_{g'}[u])`. With query bits making `T_{g'} = 0` for
    every `g' > g`, those reads return the zero block, so the answer bit is `acc_g[u]` itself.
  - With `T_0, …, T_g` non-empty, the two inputs are values in disjoint groups, set independently by the database.
    So each replacement by `0`, `1`, an input or its negation changes the answer bit for a suitable database.
  - As a function of `(x, q)`, `acc_g[u] = ⊕_{g' ≤ g} ⊕_{j} q[g't + j]·row_{g't+j}[u]` is a multilinear polynomial,
    and every assignment of `(x, q)` is a valid execution. Distinct chain wires and read outputs are distinct
    polynomials with no constant term, so `acc_g[u]` equals no other wire, and no negated wire, on every execution.
- **Answer, address gates.** An address gate of group `g` affects the answer only through the address of read `g`.
  - **Any change of block is observed.** The blocks of `DS_j` hold pairwise different linear forms of the database:
    the zero block, or a non-empty subset sum of the rows of one group, and different groups have disjoint rows. If
    a replacement makes read `g` fetch block `Y` instead of block `X ≠ Y` on some execution, the answer changes by
    `X ⊕ Y`, whatever the other reads return. That is non-zero for some database, and the database is free on that
    execution. A replacement whose address leaves `[0, S_j/w)` is not a valid circuit.
  - So it is enough that each address gate, replaced by `0`, `1`, an input or a negated input, changes the offset
    of read `g` for some `T_g`, and that it equals no other non-descendant wire or its negation as a function of
    `T_g`. The group's inputs are its `t` free query bits, so every `T_g ∈ {0,1}^t` occurs. Every other wire of the
    circuit outside this subcircuit is a constant, or depends on database bits or on other groups' query bits, so it
    cannot equal a function of `T_g` alone.
  - **The proof for all `t ≥ 2`, `g ≥ 1`.** Write `p_k = T_0 ∨ … ∨ T_k` for the OR chain (`1 ≤ k ≤ t − 1`,
    `p_{t−1} = nz`), and `d_j = T_j ∨ ¬nz` for `j ∈ J`, the 1-bits of `g mod 2^t`. The NOT gate is exempt. The
    1-sets (the `T` where the wire is 1) are:
    - `T_i`: `{T_i = 1}`;
    - `p_k`: `{T : T_0 … T_k not all 0}`;
    - `d_j`: `{0} ∪ {T_j = 1}`;
    - `¬nz`: `{0}`.
  - **Replacements of `d_j`** (inputs `T_j` and `nz`). `d_j` feeds only offset bit `j`, so it is enough that each
    replacement differs from `d_j` on some `T`:
    - by `0`, at `T = 0`;
    - by `1`, at `T = e_{j'}` for some `j' ≠ j`, which exists since `t ≥ 2`;
    - by `T_j` or `nz`, at `T = 0`;
    - by `¬T_j` or `¬nz`, at `T = e_j`.
  - **Replacements of `p_k`** (inputs `p_{k−1}`, or `T_0` when `k = 1`, and `T_k`). Every replacement `f` is a
    function of `T_0 … T_k`. `p_k` is the OR of two non-constant functions of disjoint variables, so it equals none
    of the six. Take `T` with `f(T) ≠ p_k(T)` and with `T_{k+1} = … = T_{t−1} = 0`. Then `nz` changes value on `T`,
    and so does its negation.
    - With `nz = 1` the offset value is `2^t·g + T`.
    - With `nz = 0` it is `(T ∨ (g mod 2^t)) + 2^t·⌊g/2^t⌋` (bitwise OR in the low part).
    - The parts above bit `t` are `g` and `⌊g/2^t⌋`, which differ since `g ≥ 1`. So the offset changes.
  - **No wire equals another wire or its negation.** Each pair is separated on `T ∈ {0, e_i, e_0 + e_i}`:
    - `d_j` against
      - constants: on `T = 0` and `T = e_{j'}`;
      - `T_i`, `p_k`, `nz`: on `T = 0`;
      - `¬T_i`: on `e_i` if `i = j`, otherwise on `e_i + e_j`;
      - `¬p_k`: on `e_j` if `j ≤ k`, otherwise on `e_0 + e_j`;
      - `d_{j'}`: on `e_j`;
      - `¬d_{j'}` and `¬nz`: on `0`, resp. `e_j`.
    - `p_k` against
      - constants: on `0` and `e_0`;
      - `T_i`: on `e_i` if `i > k`, otherwise on `e_{i'}` for some `i' ≤ k`, `i' ≠ i`, which exists since `k ≥ 1`;
      - `¬T_i`, `¬p_{k'}`, `¬nz`: on `0`;
      - `p_{k'}` (`k < k'`): on `e_{k'}`.
  - `costs.z_addr_test` also checks all of this mechanically on every `T`, for every group of every listed point
    and of `Z_ADDR_CASES` (§7), with the offset bits as outputs. It also checks every address value and the count
    `c_t(g)`.
- **Reads.** Every read's output wires feed XOR gates. Removing a read means connecting its consumers to a constant
  or another wire. As a function of `(x, q)`, read `g`'s output bit `u` is `⊕_j q[gt + j]·row_{gt+j}[u]`. That is a
  multilinear polynomial with no constant term, different from every other read output, chain wire, input or their
  negations. So the answer changes for some execution.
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
    `N ∈ {1000, 1025, 2049, 4097}` and for all 3 listed `K1`.
- **Reconstruction.**
  - **Row XOR `y_u = a_{1,u} ⊕ a_{2,u}`.** Take `a = u`, so the output is `y_u = row_b[u]`.
    - By `0` or `1`: choose `row_b[u]`.
    - By `a_{1,u}`: take coins `s = 0`, so every `T_g = 0` and `a_{1,u} = 0`, and `row_b[u] = 1`.
    - By `a_{2,u}`: take `s` selecting, in a group other than `g_b`, exactly one row,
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
- on every valid input of every partial decoder of `PDEC_CASES` and of all 3 listed `K1`;
- on every `T` for every address subcircuit of every group of the 3 listed points and of `Z_ADDR_CASES`;
- on every valid input of the reconstruction circuit at `(K1, w, λ_s) = (2, 8, 2)`;
- on structured witness executions of the reconstruction circuit at `(w, λ) = (16, 2)`, `(32, 3)`, `(64, 3)`,
  `(128, 4)`, `(256, 4)`, `(512, 5)` and `(512, 8)`. A refutation on a subset of the valid executions is a
  refutation.

**Kind 4 (static duplicate reads).** Reads of different groups address the same block only when both have `T = 0`
(the zero block). That happens on some executions and not on others, for example when the two `T` are non-zero.
These are adaptive coincidences, which rules §5 kind 4 excludes from padding.

**Kind 5.** The errors are zero.

## 6. Native points (rules §5)

Each listed point has `n0 ≥ 10^9`, so its only candidate at `n = 10^9` is its pad (rules §5.1). All costs below are
exact. The columns `S`, `W`, `C`, `L` and `P` are the scored costs.

| id | parameters | `n0` | `S` | `W` | `C` | `L` | `P` | `G_A` | `Σ_g c_t(g)` |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `bimz_t1_G30518` | t = 1, G = 30518 | 1,000,013,824 | 1,000,046,592 | 1,999,994,880 | 63,286 | 160,357 | 1,000,046,592 | 999,981,056 | 0 |
| `bimz_t2_G15259` | t = 2, G = 15259 | 1,000,013,824 | 1,500,053,504 | 1,000,026,768 | 63,286 | 160,357 | 2,000,060,416 | 500,019,856 | 45,712 |
| `bimz_t3_G10173` | t = 3, G = 10173 | 1,000,046,592 | 2,333,474,816 | 666,710,565 | 63,287 | 160,359 | 3,666,870,272 | 333,361,701 | 45,605 |

Pads do not change these values at `n = 10^9` (rules §5.1). The `S` column lies between `5·10^8` and `10^14`, within
the limits of rules §4.3.

**Headline point** (the declared `depir_point` check): `bimz_t1_G30518`, with
`(W, S, C, L, P) = (1,999,994,880, 1,000,046,592, 63,286, 160,357, 1,000,046,592)`.
- `W = 32768·30,518 + 30,517·32768 = 61,035·32768`, since `c_1(g) = 0` for all `g`.
- `S = (1 + 30,518)·32768`.
- `C = 30,518 + 32,768`.
- `L = G_Q + G_R = 61,496 + 98,861`, with `G_Q = 30,518 + PDec(15, 30,518) = 30,518 + 30,978`.
- `P = S`, since `G_P = 0` for `t = 1`.

## 7. Cost script and tests

`costs.py` (standard library only) has three modes.

**`size`** emits the 3 native points of §6 from the exact expressions (`z_point`, `z_addr_count`).

**`listed_circuits`** works through the 3 listed points. For each it:
- builds the query circuit and checks that its gate count is `G_Q`;
- checks the partial decoder on every valid input `b < K1`, its gate count `PDec(λ_b, K1)`, and the removable-gate
  scan;
- runs `z_addr_test` on every group `g < G`: it builds the group's address subcircuit and checks, on every
  `T ∈ {0,1}^t`, that the address is `0` for `T = 0` and `(2^t − 1)g + T` otherwise. It also checks that the gate
  count is `c_t(g)` and runs the exact single-gate scan with the offset bits as outputs. A NOT gate is admitted only
  as a direct output, that is, feeding a read address.

It also builds the reconstruction circuit at `w = 32768`, `λ_s = 8` and checks that its gate count is
`G_R = 98,861`.

**`small_case_test`** runs these checks with the same builders at small block widths `w`. The scheme is stated for
any power of two `w`; the theorem uses `w = 32768`.
1. **Partial decoders.** All `N = 2, …, 256` and `N = 1000, 1025, 2049, 4097`, on every valid input. This includes
   every case (i)/(ii) combination. Each check covers the values, the count `PDec` and the removable-gate scan.
2. **Query circuits.** `K1 = 2, …, 9` at `w = 8`, and `K1 = 2, 3, 5` at `w = 16`. Each runs on every valid index
   `i < K1·w` and every coin string `s ∈ {0,1}^{K1}`, checking `q_1 = s`, `q_2 = s ⊕ e_b`, the count `G_Q` and the
   removable-gate scan.
3. **Reconstruction.**
   - At `(K1, w, λ) = (2, 8, 2)` the circuit runs on every valid index and every pair of answers, with the count and
     the removable-gate scan.
   - At `(2, 16, 2)`, `(3, 16, 3)`, `(2, 32, 2)`, `(2, 32, 4)` and `(2, 64, 3)` it runs on every valid index against
     unit, zero, all-ones and pseudo-random answer pairs, with the count.
   - At `(w, λ) = (16, 2)`, `(32, 3)`, `(64, 3)`, `(128, 4)`, `(256, 4)`, `(512, 5)` and `(512, 8)` it runs on
     structured witness executions for every `a`, with the scan (`reconstruct_witness_test`).
4. **Whole protocol** (`z_protocol_test`) for `(t, G) = (1,2), (1,3), (1,5), (2,2), (2,3), (3,2), (2,4), (4,2)` at
   `w = 8`, and `(1, 3)` at `w = 16`. Each case:
   - builds the preprocessing circuit (count `G_P`, length `S`) and the answer circuit (count `G_A`, `R`);
   - computes every read address with the answer circuit's address subcircuits. It checks that each address is in
     `[0, S/w)` and equals `addr_g(T_g)`, and that the non-zero ones are pairwise distinct;
   - reads those blocks and runs the query and reconstruction circuits;
   - covers every index, every coin string, and the databases `0`, `1^{n0}`, every unit vector and 4 pseudo-random
     databases.

   The output is always `x_i`. This is 2,731,776 executions in total, counted as (index, coin string, database)
   triples. For a fixed index and coin string the reads are fixed, the answers are linear in `x`, and the output is
   one bit of the XOR of the two answers. So the zero and unit databases already determine the output on every
   database.
5. **Address subcircuits** (`z_addr_test`) for `t = 1, …, 6` and every group `g < 512`, on every `T`: values,
   counts and the exact scan. This is 64,512 evaluations.

## 8. Relation to published work

- **The square-root scheme.** This is the two-server XOR scheme of Chor, Goldreich, Kushilevitz and Sudan
  (*Private Information Retrieval*, FOCS 1995 / J. ACM 1998) in its square-root form: subsets of rows, with each
  server returning the XOR of the selected rows.
- **Group subset sums.** This is the preprocessing of Beimel, Ishai and Malkin (*Reducing the Servers' Computation
  in Private Information Retrieval: PIR with Preprocessing*, CRYPTO 2000 / J. Cryptology 2004). The servers store
  the XOR of every subset of every group of `t` rows, so each group costs one read.
- **What this submission adds.** In the challenge's model a read address may be computed. So:
  - The empty-subset sums of all groups are replaced by a single shared zero block. Each group's read is redirected
    to it when the group's query bits are 0, by an address subcircuit of at most `2t` gates.
  - For `t = 1` the redirect costs no gate. The address is the query bit times `b + 1`. This removes the `K1·w`
    AND gates of the plain square-root scheme: `W = 1,999,994,880` against `3,000,008,704`, at the same storage up to
    one block.
  - For `t = 2, 3` it removes the `G` stored zero records: `S = 1,500,053,504` against `2,000,027,648` (`t = 2`),
    and `2,333,474,816` against `2,666,790,912` (`t = 3`), with `W` larger by 45,712 and 45,605 address gates.

  The client is unchanged: an exact partial decoder for the non-power-of-two row count, and the bit selector of
  §4.4. The three points have `C` of 63,286 or 63,287 bits and `L` of 160,357 or 160,359 gates.

No asymptotic claims are made. All counts are exact (closed forms, the finite sum `Σ_g c_t(g)`, and the recursions
`Dec` and `PDec`).
