# Direct sums of finite-difference copies and a split full download at n = 10^9

> Written against `rules.md` revision 6.4, sections 2 to 8 (and the automatic conversions of §5.3). Every quantity
> below is an exact value for the circuits described. `costs.py` evaluates both cost theorems and lists the four
> native points and the three nominated direct sums.
>
> **Structure.** This submission uses two scheme families, and states and proves both in full so that it is
> self-contained:
>
> - **Part I** is the finite-difference theorem with 4 KiB records: Henzinger–Ragavan's construction, exactly as
>   in the challenge's starter submission. The theorem, scheme, proofs and circuits are the starter's, reproduced
>   verbatim except for the instance-specific material of §I.4.3 (verification scope, `Q` value, coverage figures
>   and tables) and §I.6. The listed instance is `(m, D) = (11, 5)`.
> - **Part II** is the split full download: each server stores one half of the database, and the client uses a
>   decoder / AND–OR-row / multiplexer selector with exactly `G_R(n0, λ)` gates (§II.0). It has three listed
>   instances.
> - **Part III** nominates three direct sums (rules §5.3), `X = (11, 5)` copies plus one split download. They
>   improve the `W within S ≤ σn` storage-budget regime for `σ = 1.1, 2, 4`.
>
> The **headline candidate** is the direct sum `(m11D5, 25, sd_n621529600_l15, 1)`, with
> W = 365,658,387, S = 1,988,486,400, C = 365,651,211, L = 1,462,677,899 and P = 6,182,790,400.

---

# Part I — Finite differences with 4 KiB records (the starter's theorem)

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR.

## I.0. The theorem

**Theorem.** Let `m` and `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, and put `r = (D−1)/2`. There is a
two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness and perfect one-server
privacy, whose circuits have, for each server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `w·2^m` |
| `R_j` (read nodes) | `V(m, r)` |
| `B_j` (distinct blocks read) | `V(m, r)` |
| `U_j` (distinct stored bits used) | `w·V(m, r)` |
| `G_A,j` (answer gates) | `m` |
| `G_P,j` (preprocessing gates) | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` (message lengths) | `m`, `w·V(m, r)` |

and, for the client,

    G_Q = Q(m, D),
    G_R = Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),

where

    Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1) · (2^p − V(p, D−t)),

and `Q(m, D)` is the number of gates of the query circuit of §I.4.3, an integer computed exactly by `costs.py`.
Hence the scored costs are

    W = w·V(m, r) + m,      S = w·2^m,      C = m + w·V(m, r),
    L = Q(m, D) + Σ_{s=2..r} C(m, s) + w·(4·V(m, r) − 3) + 3·(w − 1),
    P = w·2^m + w·Z(m, D),

with error bounds ε_c = ε_p = 0 (perfect).

## I.1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` binary wires. Its low 15 bits are the copy number
`c = i mod w`, and the remaining bits are the rank `s = ⌊i / w⌋ ∈ [C(m, D)]`. Because `w = 2^15`, both are wiring.
The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order, that is, the unique `S = {c_1 < … < c_D}` with
`s = Σ_{t=1..D} C(c_t, t)` (the combinatorial number system).

**Polynomials.** Write the database as `w` copies. Copy `c` has one coefficient `a^c_T = x_{w·rank(T) + c}` for
each `D`-subset `T ⊆ [m]`, and defines the homogeneous multilinear polynomial

    f_c(y) = ⊕_{|T| = D} a^c_T · Π_{p ∈ T} y_p,    y ∈ {0,1}^m.

**Stored structure (both servers identical).** For every `y ∈ {0,1}^m`, block number `int(y)` holds the `w` bits
`f_0(y), …, f_{w−1}(y)`, bit `c` of the block being `f_c(y)`. So `S_j = w·2^m`, and every block is one record.

**Query.** The client computes the membership vector `v = 1_S` from `s`, draws `z` uniformly from `{0,1}^m`
(m fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ v` to server 2. It keeps `v` and `c`.

**Answer.** Server `j` receives `q_j`. For each set `E ⊆ [m]` with `|E| ≤ r`, in a fixed public order (by size,
then lexicographically), it reads block `int(q_j ⊕ 1_E)` and sends it. The answer is these `V(m, r)` blocks in
order, `w·V(m, r)` bits.

**Reconstruction.** For every listed `E`, the client forms the predicate `π_E = [E ⊆ S]`. It XORs, bitwise over the
`w` positions, all blocks (from both servers) whose `E` has `π_E = 1`, and outputs bit `c` of the result.

## I.2. Correctness

Fix the database, the index (so `c` and `S`, `|S| = D`) and `z`.

**Lemma 1.** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`.

*Proof.* By linearity it suffices to treat one monomial `g(y) = Π_{p ∈ T} y_p` with `|T| = D`. If some
`p ∈ S \ T`, pair each `U ⊆ S` with `U △ {p}`: `g` does not depend on coordinate `p`, so the two terms are equal
and cancel. Otherwise `S ⊆ T`, and as `|S| = |T|`, `T = S`. Then the sum factors as
`Π_{p ∈ S} ((z_p ⊕ 0) ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2.** The blocks the client XORs are exactly `f(z ⊕ 1_U)` for each `U ⊆ S`, each once.

*Proof.* From server 1, the block for `E` is `f(z ⊕ 1_E)`; with `E ⊆ S` this covers every `U ⊆ S` with
`|U| ≤ r`. From server 2, the block for `E` is `f(z ⊕ 1_S ⊕ 1_E)`; with `E ⊆ S` this is `f(z ⊕ 1_{S \ E})` and
covers every `U = S \ E` with `|U| = D − |E| ≥ D − r = r + 1`. Since `D = 2r + 1`, every `U ⊆ S` has exactly one
of `|U| ≤ r` and `|U| ≥ r + 1`. Different `E` on the same server give different `U`. ∎

Bit `c` of the XOR is therefore `a^c_S = x_i`, for every database, index and coin string: correctness is perfect.

## I.3. Privacy

Server `j`'s view is its structure `DS_j`, which is a fixed function of the database, and the query `q_j`. The
blocks it reads and the answer it sends are deterministic functions of these two, and servers use no coins.
`q_1 = z` is uniform on `{0,1}^m`, and for every fixed `v`, `q_2 = z ⊕ v` is uniform too. So for every database
and every two indices, each server's complete view has exactly the same distribution: privacy is perfect.

## I.4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).
Every circuit below folds constants, removes unreachable gates, and uses one uniform structural construction across all `(m, D)` (no size-capped pruning). Section I.4.3 states plainly which `(m, D)` have been exhaustively verified to contain zero single-gate restricted-ODC removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s); the listed instance `(11, 5)` is among them, and larger unlisted instances are covered by the uniform construction only.

### I.4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a constant.
Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1` and
lie inside `y` below `p`. So `F(y)` is non-constant iff, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`,
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part
(`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least
`D − t + 1` gives `Z(m, D)` charged gates per copy. Their input pairs are distinct, so no two gates merge. The
`w` copies are independent, giving `w·Z(m, D)`. Every output is written to the structure (`S_j` bits), and every
block can be read (any `y` is a possible `q_j ⊕ 1_E`), so no stored bit is padding.

### I.4.2 Answer: `G_A,j = m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

The read for `E` uses the address `int(q_j ⊕ 1_E)`, whose bits are `q_{j,p}` for `p ∉ E` and `¬q_{j,p}` for
`p ∈ E`, with constant base 0. The circuit computes `¬q_{j,p}` once for each `p` and reuses it, so it uses `m` NOT
gates; every coordinate lies in some `E` because `r ≥ 1`. There are `V(m, r)` read nodes. Their addresses are
distinct for every `q_j`, giving `B_j = V(m, r)`. Every bit of every block read is an answer output, giving
`U_j = w·V(m, r)`. The answer is the concatenation of the read outputs, which is wiring.

### I.4.3 Query: `G_Q = Q(m, D)`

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
(rules §3, §8).

**Restricted-ODC verification scope (exhaustive vs. sampled):**
- *Exhaustively verified `0` removable gates (`{0, 1, a, ¬a, b, ¬b}` and absorbable `NOT`s):* all **83** odd-`D`
  parameter pairs with `3 ≤ D ≤ m/2` and `C(m, D) ≤ 50,000` (`D = 3, m = 6..67`; `D = 5, m = 10..24`;
  `D = 7, m = 14..18`; `D = 9, m = 18` — covering all 10 exhaustive small cases and **the listed instance**
  `(11, 5)` (`C(11, 5) = 462` ranks, in `D = 5, m = 10..24`; `(11, 5)` is moreover itself one of the 10 exhaustive
  `SMALL_CASES`, so its query circuit is checked on every input by `small_case_test()`).
- *Instances with `C(m, D) > 50,000`* (none is listed in this submission) are covered by the uniform structural
  construction only. No all-`(m, D)` analytic proof is claimed that rules out an isolated multi-step arithmetic
  coincidence at such unverified sizes; the padding rule (rules §5) concerns listed points, and the listed point
  lies in the exhaustively verified set above.

**Exact `Q(m, D)` value for the listed point:** `Q(11, 5) = 311`.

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
  `f_trace_opcodes = True`) as the sets of `(co_qualname, f_lineno)` and `(co_qualname, f_lasti)` pairs executed
  inside `costs.py`:
  - *during `build_unrank`:* **322** lines / **2,494** instructions executed by the 10 exhaustive `SMALL_CASES`
    alone vs. **293** lines / **2,347** instructions executed by the listed `PARAMS = [(11, 5)]` (**0** missing lines,
    **0** missing instructions);
  - *during full `build_query`:* **332** lines / **2,668** instructions by `SMALL_CASES` vs. **303** lines /
    **2,454** instructions by the listed `PARAMS` (**0** missing lines, **0** missing instructions).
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

| Construction branch | Exhaustive firings (`SMALL_CASES`) | Listed `PARAMS` firings (`(11, 5)`) | Exhaustive `(m, D)` cases firing it |
|---|---:|---:|---|
| `block_hull_collapse` | 8 | 0 | `(15,3)`×8 |
| `carry_kb0` | 523 | 68 | `(6,3)`×8, `(7,3)`×16, `(8,3)`×22, … (all 10) |
| `carry_kb1` | 536 | 71 | `(6,3)`×15, `(7,3)`×22, `(8,3)`×29, … (all 10) |
| `const_zero` | 38 | 5 | `(6,3)`×3, `(7,3)`×3, `(8,3)`×3, … (all 10) |
| `iv_hull_collapse` | 1 | 0 | `(15,3)`×1 |
| `rule1_skip_t1` | 63 | 6 | `(6,3)`×3, `(7,3)`×4, `(8,3)`×5, … (all 10) |
| `rule2_trim_rem_w` | 176 | 24 | `(6,3)`×6, `(7,3)`×8, `(8,3)`×10, … (all 10) |
| `rule3_cap_prefix_skip` | 18 | 1 | `(8,3)`×1, `(9,3)`×1, `(10,3)`×1, … (8 cases) |
| `rule3_only_msb_ge` | 1 | 0 | `(6,3)`×1 |
| `rule4_normal_kb0` | 346 | 51 | `(6,3)`×5, `(7,3)`×8, `(8,3)`×11, … (all 10) |
| `rule4_normal_kb1` | 335 | 47 | `(6,3)`×7, `(7,3)`×11, `(8,3)`×16, … (all 10) |
| `rule4b_1step_kb0` | 13 | 2 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_1step_kb1` | 15 | 2 | `(6,3)`×1, `(7,3)`×1, `(8,3)`×1, … (all 10) |
| `rule4b_multistep_kb1` | 2 | 0 | `(14,7)`×2 |
| `rule4b_pend_skip` | 4 | 0 | `(14,7)`×4 |
| `rule5_guarded` | 222 | 28 | `(6,3)`×7, `(7,3)`×10, `(8,3)`×13, … (all 10) |
| `rule5_t1_dom` | 12 | 2 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (6 cases) |
| `rule5_unguarded` | 17 | 2 | `(6,3)`×2, `(7,3)`×2, `(8,3)`×2, … (all 10) |
| `rule5b_final_p1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |
| `rule5b_skip_or_above` | 1 | 0 | `(7,3)`×1 |
| `rule5b_stay1` | 2 | 0 | `(6,3)`×1, `(7,3)`×1 |

In addition, `small_case_test()` runs supplementary functional checks on `REGIME_CASES` (9 larger instances
including the starter's six `10^9`/`10^{16}`/`10^{24}` points; 205 to 239 deduplicated deterministic `(s, z)` inputs
per case, +143,832 output-wire checks → 2,058,814,168 total in ~8–11 s); **no** rules §8.5 branch coverage is claimed
from `REGIME_CASES`.

### I.4.4 Reconstruction: `G_R`

- **Predicates.** `π_∅ = 1`, and `π_{{p}} = v_p` is a wire. For `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ v_{max E}`
  is one AND: `Σ_{s=2..r} C(m, s)` gates.
- **Accumulation.** There are `N = 2·V(m, r)` blocks, `V(m, r)` from each server. For every block except the two
  with `E = ∅`, AND each of its `w` bits with `π_E`: `w·(N − 2)` gates. XOR the `N` masked blocks bitwise:
  `w·(N − 1)` gates. Together that is `w·(2N − 3) = w·(4·V(m, r) − 3)`.
- **Selection.** Output bit `c` with a tree of `w − 1` two-way multiplexers `a ⊕ (sel ∧ (a ⊕ b))`, 3 gates each,
  on the 15 wires of `c`: `3·(w − 1)`.

No gate here has a constant input, and all input pairs differ, so the total is exact.

## I.5. The cost theorem

Collecting §I.4, each server has `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`, `G_A,j = m`,
`G_P,j = w·Z(m, D)`, `C_q,j = m` and `C_a,j = w·V(m, r)`. The client has `G_Q = Q(m, D)` and `G_R` as in §I.4.4. Both
servers are identical, so each maximum in the scored costs is that server's value:

    W = w·V(m, r) + m,   S = w·2^m,   C = m + w·V(m, r),   L = G_Q + G_R,   P = w·2^m + w·Z(m, D),

with perfect correctness and perfect privacy. These are exact values, not bounds, for the circuits described.
`costs.py` evaluates exactly these expressions (`point(m, D)`).


## I.6. Native point of Part I

`costs.py` declares one finite-difference instance, `(m, D) = (11, 5)` (`PARAMS = [(11, 5)]`, id `m11D5`). It
satisfies the side conditions (`D = 5` odd, `3 ≤ 5 ≤ 5.5`). With `r = 2`:

| Quantity (per server, both identical) | `(11, 5)`, `r = 2` |
|---|---:|
| `n0 = w·C(11, 5)` | 32768·462 = 15,138,816 |
| `S_j = w·2^11` | 67,108,864 |
| `R_j = B_j = V(11, 2)` | 1 + 11 + 55 = 67 |
| `U_j = w·V(11, 2)` | 2,195,456 |
| `G_A,j = m` | 11 |
| `G_P,j = w·Z(11, 5)` | 32768·5,120 = 167,772,160 |
| `C_q,j = m`, `C_a,j = w·V(11, 2)` | 11, 2,195,456 |
| `G_Q = Q(11, 5)` | 311 |
| `G_R = C(11, 2) + w(4·67 − 3) + 3(w − 1)` | 55 + 8,683,520 + 98,301 = 8,781,876 |

This point is used only inside the direct sums of Part III (its own copies at `n = 10^9`, `k = 67`, would need
`S ≈ 4.5n`; that automatic copies candidate is not part of the headline).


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
  `costs.sd_build_decoder`), so no NOT gate is ever built.

For `k ≥ 2` the `2^k` emitted gates compute `2^k` distinct functions; their inputs are non-constant and never two
copies of one wire or a wire and its negation, and no two have the same `(table, inputs)` key (gates sharing an
input pair, e.g. all four gates when `k = 2`, differ in their truth table), so none folds or merges, and every sub-decoder output is used by some emitted gate. Hence
`Dec(k) = 2^k + Dec(⌈k/2⌉) + Dec(⌊k/2⌋)` and `Dec(1) = 0`. (Since `λ ≥ 2`, all `L_b` are gate outputs.)

**(b) Rows, `(R − 1)(2^{λ+1} − 1) + (2ρ − 1)` gates.** For each row `a` and each position `u = a·2^λ + b` in it, one
AND gate `T_{a,b} = L_b ∧ y_u`; then `z_a = T_{a,0} ∨ T_{a,1} ∨ … ∨ T_{a,last}` as a left-to-right chain of OR gates.
A full row costs `2^λ` ANDs and `2^λ − 1` ORs, the last row `ρ` ANDs and `ρ − 1` ORs. All gate inputs are distinct
non-constant wires (each `y_u` is used once), so nothing folds or merges.

**(c) Row multiplexer, `3(R − 1)` gates.** `out = ` the reference mux-tree construction (as `reference_circuits.build_mux_tree`; `costs.sd_build_mux_tree` is an identical copy,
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
   gates). The same test also checks every gate against every other existing non-descendant wire and its
   negation over the same executions, and finds no match. These cases include last rows with `ρ = 2` and full last rows `ρ = 2^λ`.
3. **Pattern test** on 12 larger cases (`λ = 4, …, 7`): every index against the databases `0`, `1^{n0}`, `e_i`,
   `¬e_i` and 8 pseudo-random databases.
4. **Closed-form count check** on 2,521 parameter pairs (`λ = 2, …, 8`, many `n0` for each, two `λ = 15`
   instances including `n0 ≡ 18944 (mod 2^15)` and one `λ = 14` instance with `n0 ≡ 2560 (mod 2^14)`, as at the
   listed points): built gate count `= G_R(n0, λ)`.

The rest of the theorem (`S_j`, `R_j`, `B_j`, `U_j`, `G_A,j`, `G_P,j`, `C_q,j`, `C_a,j`, `G_Q`) consists of the
closed forms of §II.0, which `costs.sd_point()` evaluates literally. The circuits at the listed points (`n0` up to
`8.5·10^8`) have up to about `1.7·10^9` gates and are not built; their counts are the closed form proved in §II.4.3
and checked against the builder above, including at `λ = 15` with the last-row length `ρ = 18,944` and at `λ = 14`
with `ρ = 2,560`, exactly as at the listed points.

## II.5. The cost theorem

Collecting §II.4: `S_j = h_j`, `R_j = B_j = ⌈h_j/w⌉`, `U_j = h_j`, `G_A,j = G_P,j = 0`, `C_q,j = 0`, `C_a,j = h_j`,
`G_Q = 0`, `G_R` as in §II.0, perfect correctness and privacy. Since `h1 ≥ h2`, every maximum is attained by server 1:

    W = w·⌈h1/w⌉,   S = h1,   C = h1,   L = G_R,   P = h1.


## II.6. Native points of Part II

Three split-download instances (`SD_PARAMS`), used as the `Y` parts of Part III. `λ` minimises `G_R` at each `n0`
(checked against `λ ± 1`). All side conditions hold (`λ ≥ 2`, `n0 > 2^λ`, `ρ ≥ 2`); `n0` is even, so
`h1 = h2 = n0/2`.

| id | `n0` | `λ` | `R = ⌈n0/2^λ⌉` | `ρ` | `h_j = S_j = U_j = C_a,j` | `R_j = B_j` | `G_R` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `sd_n848611840_l15` | 848,611,840 | 15 | 25,898 | 18,944 | 424,305,920 | 12,949 | 1,697,308,709 |
| `sd_n621529600_l15` | 621,529,600 | 15 | 18,968 | 18,944 | 310,764,800 | 9,484 | 1,243,130,369 |
| `sd_n121948672_l14` | 121,948,672 | 14 | 7,444 | 2,560 | 60,974,336 | 1,861 | 243,928,941 |

For example `G_R(621,529,600, 15) = Dec(15) + 18,967·65,535 + (2·18,944 − 1) + 3·18,967
= 33,236 + 1,242,999,345 + 37,887 + 56,901 = 1,243,130,369`. `G_A = G_P = C_q = G_Q = 0`.

---

# Part III — Nominated direct sums at n = 10^9

## III.1 The nominations

`costs.nominations()` returns three automatic direct sums `(X, a, Y, b)` (rules §5.3), all at `n = 10^9`. In each,
`X = m11D5` (Part I, `n_X = 15,138,816`) and `Y` is a split-download point of Part II with `b = 1`:

| # | `(X, a, Y, b)` | `a·n_X + b·n_Y` | budget |
|---|---|---|---|
| 1 | `(m11D5, 10, sd_n848611840_l15, 1)` | 151,388,160 + 848,611,840 = 10^9 | `S ≤ 1.1n` |
| 2 | `(m11D5, 25, sd_n621529600_l15, 1)` (headline) | 378,470,400 + 621,529,600 = 10^9 | `S ≤ 2n` |
| 3 | `(m11D5, 58, sd_n121948672_l14, 1)` | 878,051,328 + 121,948,672 = 10^9 | `S ≤ 4n` |

Coverage `a·n_X + b·n_Y ≥ n` holds with equality.

**Correctness and privacy.**
- Both parts are perfectly correct and perfectly private (§I.2–§I.3 and §II.2–§II.3).
- So the correctness error of each sum is `max(0, 0) = 0`, and its privacy error is `0 + 0 = 0 ≤ 2^{-128}`.
  This is the validity condition of rules §5.3.
- The client queries both parts with independent coins. The split download has no query: `C_q = 0`, and its
  server "view" is the empty query. The part that does not hold `i` receives a valid dummy query (rules §5.3).

**Costs.** All costs follow from the rules §5.3 table and the per-server values of §I.6 and §II.6:
- `S_X = w·2^11` is a multiple of `w`, so `S̄_X = S_X`.
- Server 1 and server 2 are identical in both parts, since each `n_Y` is even.
- `D`, `E` and `M` are the reference circuits of `checkers/reference_circuits.py`.

| # | `S = a·S̄_X + S_Y` | `R = a·67 + R_Y` | `G_A = 11a` | `W = w·R + G_A` | `C = 11 + a·2,195,456 + h_Y` | `P = S + a·G_P,X` |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 1,095,394,560 | 13,619 | 110 | 446,267,502 | 446,260,491 | 2,773,116,160 |
| 2 | 1,988,486,400 | 11,159 | 275 | 365,658,387 | 365,651,211 | 6,182,790,400 |
| 3 | 3,953,288,448 | 5,747 | 638 | 188,318,334 | 188,310,795 | 13,684,073,728 |

The client cost is `L = G_Q,X + G_Q,Y + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, 1) + 3`. Here
`G_Q,X = 311`, `G_Q,Y = 0`, `Sel(Y, 1) = G_R,Y`, and
`Sel(X, a) = min(G_R,X + 2·M(a, C_a,X), a·G_R,X + M(a, 1))`, where the second option is the smaller:

| # | `D(n, n_X)` | `E(n, a·n_X)` | `D(n, n_Y)` | `Sel(X, a)` (options) | `G_R,Y` | `L` |
|---|---:|---:|---:|---|---:|---:|
| 1 | 157 | 25 | 59 | min(127,336,500, 87,818,787) = 87,818,787 | 1,697,308,709 | 1,785,128,051 |
| 2 | 157 | 27 | 60 | min(324,927,540, 219,546,972) = 219,546,972 | 1,243,130,369 | 1,462,677,899 |
| 3 | 157 | 25 | 208 | min(759,627,828, 509,348,979) = 509,348,979 | 243,928,941 | 753,278,624 |

The protected `depir_point` check in `submission.json` validates the headline sum, #2. Running the same checker on
the same native points from `costs.py` (mode `size`) with conversions #1 and #3 reproduces the other ten numbers;
this was done locally. The storage limits of rules §4.3 hold:
`5·10^8 ≤ S ≤ 10^14`.

## III.2 What the sums achieve

The split download alone (Part II at `n0 = 10^9`) has `W = 500,006,912` at `S = n/2`. For comparison:

- the best finite-difference copies within `S ≤ 4n` are `(7, 3) × 872`, with `W = 228,595,672`;
- no finite-difference instance fits `S ≤ 2n` at all: the smallest `S/n` of an instance is
  `2^m / C(m, D) ≥ 3.2` at `(6, 3)`.

`X` costs about `0.145` units of `W` per database bit it serves (`2,195,467 / 15,138,816`), against `0.5` for the download. Their `W` values within each storage
budget are:

| budget | this submission | ratio to the split download's `W` |
|---|---:|---:|
| `S ≤ 1.1n` | 446,267,502 | 0.893 |
| `S ≤ 2n` | 365,658,387 | 0.731 |
| `S ≤ 4n` | 188,318,334 | 0.377 (and 0.824 of `(7, 3) × 872`) |

The parameters were found by exhaustive search over the odd-`D` finite-difference instances with `m ≤ 2D + 8`, every
copy count `a`, and the split-download remainder, using the exact formulas above.

---

# Relation to published work (both parts)

- **Part I.** This is Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and
  Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008): Construction 3.1 / Fig. 3 with Theorem 3.8 for odd `D`.
  It uses the binary field, truth-table storage, and `w` copies sharing one query, as in the challenge starter,
  whose text §I.0–§I.5 reproduces.
- **Part II.** This is the trivial download scheme (Chor, Goldreich, Kushilevitz and Sudan, FOCS 1995 /
  J. ACM 1998), split across two servers so that each stores half of the database. The client uses Klein and
  Paterson's storage-access selector construction (IEEE Trans. Computers, 1980), whose size is
  `2n + Θ(√n)` when `2^λ` is of order `√n`. Here only the exact count `G_R(n0, λ)` is claimed, at every `λ` in
  range.
- **Part III** uses only the challenge's automatic direct-sum conversion (rules §5.3).
- **What is new here.** The parameter choices, chiefly the observation that a direct sum of a few dozen
  finite-difference copies with a split download beats both components inside the low storage budgets. Also new
  are the exact accounting and irredundancy arguments of Part II, and the instance tables. No new mathematical claim
  is made.
