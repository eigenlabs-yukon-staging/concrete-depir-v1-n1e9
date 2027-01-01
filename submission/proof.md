# Masked matrix two-server PIR with preprocessed chunk tables: exact costs

> Written against `rules.md` revision 6.4, sections 2 to 8. The two-server masked matrix scheme with chunk-subset
> parity tables stored by both servers, a parity-completed short query, perfect correctness and perfect one-server
> privacy. This package declares 5 native points at $n = 10^9$ (§8). Every cost is an exact integer; each gate count is labelled
> **closed form** (proved here) or **procedure-defined** (the number of gates of the circuit that the stated procedure
> builds; `costs.py` builds it and counts it).

**Notation.** $w = 32768 = 2^{15}$ (one block). $\binom{a}{b}$ is zero for $b<0$ or $b>a$.
$F(m,r)=\sum_{i=0}^{\min(m,r)}\binom{m}{i}$, with $F(m,r)=0$ for $r<0$ (the code's `ball`).
$\operatorname{wd}(N)=\lceil\log_2 N\rceil=(N-1)$`.bit_length()` (the code's `width`; $\operatorname{wd}(1)=0$).
$[a,b)$ is an integer interval; $[P]$ is 1 if $P$ holds, else 0. Integers are little-endian bit vectors.
Bit arithmetic is over $\mathbb F_2$, $\oplus$ is XOR. For a set $U$ of coordinates, $1_U$ is its indicator vector.
A gate is a function of at most two bits; a 4-bit *table* $t$ defines $f(x,y)=(t\gg(2x+y))\,\&\,1$, so
`0b1000` is AND, `0b1110` OR, `0b0110` XOR, `0b0100` is $x\wedge\neg y$, `0b0010` is $\neg x\wedge y$,
`0b0001` is NOR.

---

## 0. The theorem

**Claim scope.** This filing claims only the five tuples of section 8. The general derivation below supplies their cost formulas.

**Theorem.** Let $w=32768$. For every $(K,M,k)$ with
$$K\ge3,\qquad 2\le M\le K,\qquad k\ge1$$
(the range of `rect_point((K,), 'tab', (M,), k, 'stripes', short=True)`: its assertions are $K\ge3$, $k\ge1$, chunk
count $\ne1$, and `classes` needs $M\le K$), the scheme of §§2–3, **with its circuits as built by the stated
procedures**, has perfect correctness ($\varepsilon_c=0$) and perfect one-server privacy ($\varepsilon_p=0$); both
servers have the per-server quantities $S$, $R$, $B=R$, $U$, $G_A$, $G_P$, $C_q$, $C_a$ and the client the costs $G_Q$,
$G_R$ of §3.5, all exact values. Declared error bounds: `kc = kp = "perfect"`.

**Absence of padding (rules §5, full arbitrary-wire standard)** is proved in §4 for the full-stripe power-of-two-$k$
sub-family
$$K\ge 5,\qquad 2\le M\le K,\qquad k=2^a w\ \ (a\ge 0),$$
and explicitly certified for all 5 native points declared by this package at $n=10^9$ (§8, all with $K=30{,}518$,
$k=w=32{,}768$, $M\in\{1454,2671,3338,4578,7630\}$). At every such point `cdg_digits` has zero gates (pure wiring),
every stripe is full (zero layout selection gates, chunk decoders, or flags), and every stage — query (reduced decoder
and flips), preprocessing, server answer (completion chain and accumulation), and reconstruction — is proved free of
padding against $0,1$, own inputs, and **any non-descendant existing wire or its negation** (§4), backed by an executed
exhaustive 30,518-digit real-size all-wire decoder check in `costs.py` (`part: certify`, version-stable without `sys.settrace`).

## 1. Preliminaries

### 1.1 Circuit builder

All circuits are built with the challenge's `Circuit` class (section 1 of `costs.py`, unchanged). Its `gate`
method folds constant inputs, single-argument tables, $f(x,x)$ and $f(x,\neg x)$ to a constant, a wire or a NOT;
canonicalises argument order; and merges structurally identical gates (memo on `(table, a, b)`). `NOT`
cancels double negation and is memoised. `Circuit.size(outputs)` counts the gates and NOT nodes reachable from
the outputs. A procedure-defined count is always `Circuit.size` of the stated outputs, i.e. it counts exactly
the gates that feed an output.

Several builders work with **signed literals** $(v,n)$ meaning $v\oplus n$, and a literal gate `lgate(t, a, b,
allow_neg_out)` (`cc._lit_ops`): the input polarities are absorbed into the table; the result is folded exactly
as `Circuit.gate` folds (constants, equal inputs, single-argument tables); otherwise one gate is emitted, and if
`allow_neg_out` holds and $f(0,0)=1$ the complemented table is emitted and the literal is returned negated. So
negations never cost a gate inside a builder; they are paid only where a builder finally materialises a negated
literal as a wire (by an explicit `NOT`, which is then counted by `size`).

### 1.2 Exact pruning over a valid interval: `cdg.prune_exact` (procedure)

The digit module (§1.3) works on an intermediate representation (IR) of 2-input gates on signed literals and emits
it into the `Circuit` at the end (`cdg._emit`: a gate wanted only negated at an output is stored complemented and its
consumers absorb the inversion, so outputs are positive wires and no NOT is created).

```
cdg.prune_exact(ir, outs, N):            # the n_in inputs hold an integer v in [0, N)
  repeat:
    val := truth table of every IR node over v in [0, N)          (bit-sliced)
    merge every gate whose table equals a constant, an earlier node's table, or its complement, into that literal
    if something was merged: rebuild, continue
    for g over gates in reverse order:
      for f in (0, 1, a, not a, b, not b):                         # a, b = inputs of g
        if replacing g by f changes no output literal on any v in [0, N) (exact propagation): rebuild with g := f;
           restart
    if nothing changed: return (ir, outs)
```

**Lemma 1.1 (soundness).** On every $v\in[0,N)$ the pruned IR has the same output values as the original, and at the
fixed point no gate is constant, equal (up to complement) to an earlier node, or replaceable by
$\{0,1,a,\neg a,b,\neg b\}$ on $[0,N)$.

*Proof.* Every merge or replacement is accepted only if all outputs keep their values on every $v\in[0,N)$ (merges
by equal truth tables, replacements by exact propagation through the current IR); the loop stops only when a full
pass accepts nothing. ∎

### 1.3 Mixed-radix digits: `cdg_digits` (procedure-defined count)

The index digits come from the shared clean digit module, shipped unchanged as `clean_digits.py` (version 1.3) beside `costs.py` and loaded by `costs.py` under the names `cdg_*` (e.g. `cdg_digits = clean_digits.digits`); functions without such an alias are cited as `cdg.<name>` (the module object
`costs.cdg`). For fields
$(r_0,\dots,r_{t-1})$ (least significant first; the last field is the remaining quotient) and capacity $N$
($=\prod r_p$ here), `cdg_digits_size` builds the digit circuit on $\operatorname{wd}(N)$ index wires and returns
`Circuit.size` of all digit wires.

```
cdg._digits_ir(x, (r_0..r_{t-1}), N, top_dc flags):
  rem := N
  for p = 0 .. t-2:  nxt := ceil(rem / r_p)
                     (x, digit_p) := cdg._divide(x, r_p, quotient bits = wd(nxt), bound = rem, top_dc_p)
                     rem := nxt
  digit_{t-1} := low wd(r_{t-1}) wires of x

cdg._divide(x, K, qb, bound, top_dc):        # x holds D in [0, bound)
  K = 2^tz:            quotient x[tz : tz+qb], remainder x[:tz]                      (wiring)
  K = 2^tz * K_o, tz>0: remainder low bits x[:tz]; recurse on x[tz:] with ceil(bound/2^tz)
  K odd >= 3: r := [], rmax := 0, first := True
    for j = len(x)-1 down to 0:
      xv := [x_j] + r;  xmax := min(2 rmax + 1, (bound-1) >> j)
      if xmax < K: r := xv, rmax := xmax; continue                                   (no gates)
      instantiate the cached step template (K, |xv|, xmax, last = (j = 0), j > 0, top_dc and j = 0),
        pruned by cdg.prune_exact over xv in [0, xmax] if this is the first non-skipped step (and xmax < 2^20)
      quotient bit j := ge;  r := new remainder;  rmax := min(K-1, xmax)

step template on xv (restoring step, carry-delta form):
  c_0 := 0;  c_{p+1} := (xv_p OR c_p) if bit p of 2^|xv| - K is 1 else (xv_p AND c_p);  ge := c_|xv|
  w_diff := bitlen(xmax - K);  d := wd(K)
  for p < d:  p = 0:                    r_0 := xv_0 XOR ge
              p >= w_diff:              r_p := xv_p, or xv_p AND NOT ge if some value in [K, xmax] has bit p set
              p = d-1, last, top_dc, bit p of the constant is 0, c_p not constant:  r_p := xv_p XOR c_p
              p = d-1, j > 0, 3K <= 2^(d+1):  r_p := xv_p XOR ge
              otherwise:                r_p := xv_p XOR (ge AND (c_p or NOT c_p, by bit p of the constant))
```

`top_dc` is set for a field that is decoded, is not the last field, takes all $K$ values, and has $K\ge5$, $K$ not a
power of two and $K\ne2^k+1$ (`cdg_decoder_top_dc`). In this package no field qualifies: the only decoded field is the last one (the coordinate $c$).

**Lemma 1.2 (correctness; Lemmas D1, D2, D5 of the clean digit module, restated).** For every index in $[0,N)$ the digit wires carry the
mixed-radix digits, except that the top bit of a `top_dc` field may be wrong exactly when its low $w-1$ bits are
$\ge r=K-2^{w-1}$, where its decoder ignores the top bit (§1.4).

*Proof.* (D1) Step $j$'s input $xv_j=\lfloor D'/2^j\rfloor\bmod 2K_o$ ranges exactly over $[0,$ `xmax`$]$ at the
first non-skipped step, because the dividend ranges over a full interval; later fields' dividends are previous
quotients, again full intervals. (D2) The template is the restoring step: `ge` $=[xv\ge K_o]$ is the carry out of
$xv+(2^{|xv|}-K_o)$, and the remainder bit $p$ of $xv-K_o\,ge$ is $xv_p\oplus ge\wedge(\text{constant bit}\oplus c_p)$.
The shortcuts are exact on the reachable states: $p=0$ (the constant is odd, $c_0=0$); $p\ge w_{\rm diff}$ (with
$ge=1$, $xv-K_o<2^{w_{\rm diff}}$; and $xv_p=0$ whenever $ge=1$ if no value of $[K_o,$`xmax`$]$ has bit $p$); the
`small_m` rule at $p=d-1$, $j>0$, which may add $2^{d-1}$ to the encoding of a remainder $R\ge 2^d-K_o$; the next step
reads $xv'=2R+x'+2^d\ge K_o$ with the same $ge'$, carries and low $d$ bits, so the encoding is corrected there (and it is
never used at $j=0$). The pruned first-step template keeps all outputs on its exact reachable interval (Lemma 1.1).
(D5) With top_dc, $r_{d-1}=xv_{d-1}\oplus c_{d-1}$ differs from the true bit $xv_{d-1}\oplus(ge\wedge c_{d-1})$ only when
$ge=0$, $c_{d-1}=1$, i.e. $xv\bmod 2^{d-1}\ge r_o$; then the field's low part is $\ge r$ and the decoder input
$d+h$ decodes to $\{d\}$. ∎

### 1.4 One-hot decoders `cdg_decode` (closed forms)

For a digit on $W=\operatorname{wd}(K)$ bits $b_0..b_{W-1}$, $K\ge5$, let $h=2^{W-1}$, $r=K-h\in[1,h]$,
$\tau=b_{W-1}$. *Tree nodes* $N(u,t)=[x\bmod2^{t+1}=u]$, $1\le t\le W-2$, built as $N(u,t)=N(u\bmod2^t,t-1)\wedge
\lambda_t(u)$ ($\lambda_t(u)=b_t$ or $\neg b_t$ by bit $t$ of $u$; $N(u,0)$ is a literal, not a gate). *Leaves*
$L_v=N(v,W-2)$. **Full**: $e_v=L_v\wedge\neg\tau$ and $e_{h+v}=L_v\wedge\tau$ for $v<r$ (for $r=1$, $e_h=\tau$),
$e_v=L_v$ for $r\le v<h$. **Reduced** (matrix; letter 0 is never consumed): no $e_0$; if $r=1$, $e_h=\tau$ and $L_0$ is
not built; if $2\le r\le h/2$ (and the field is not `top_dc`), $e_h=N(0,t^*)\wedge\tau$ with $t^*=\operatorname{wd}(r)-1$
and $L_0$ is not built (on $[h,K)$ the bits from $\operatorname{wd}(r)$ to $W-2$ are 0); otherwise $e_h=L_0\wedge\tau$.
Input negations are absorbed into the gate tables; every output is a positive wire.

**Lemma 1.3.** The decoder computes $e_v=[x=v]$ for every digit $x\in[0,K)$ (the letters present), with exactly

$$\texttt{cdg\_decode\_size}(K)=\begin{cases}4&K=4\\2K-5&r=1\\2K-4&\text{otherwise}\end{cases}\ (K\ge4),\qquad
\text{reduced: }\begin{cases}3&K=4\\2K-7&r=1\\2K-6&2\le r\le h/2\ (\text{drop0})\\2K-5&\text{otherwise}\end{cases}$$

gates (full $K=2,3$: 1; reduced $K\le3$: 0), all live, none folding or merging.

*Proof.* The nodes of layers $1..W-2$ number $4+8+\dots+2^{W-1}=2h-4$; the full outputs add $r$ gates for $v<r$ and $r$
for $h+v$ if $r>1$: $2K-4$, or $2K-5$ for $r=1$. Reduced: $e_0$ is not built ($-1$); for $r=1$, $L_0$ fed only $e_0$
($-1$ more); for drop0, $e_h$ moves from $L_0$ to $N(0,t^*)$ and $L_0$, whose only other consumer was $e_0$, is not
built ($-1$ more); otherwise $L_0$ still feeds $e_h$. All gates have distinct (table, operands) on non-constant
operands. Correctness: $x<K$ and $\tau=1$ imply $x\bmod h<r$; for drop0, $x\in[h,K)$ has $x-h<r\le2^{t^*+1}$. ∎

**$G_Q$ of the digits and decoders** (`digit_query_gates(fields, modes)`): the built `cdg_digits` circuit
(procedure-defined) plus, per decoded field, `cdg_decode_size` (closed form), the decoder gates being new gates on the
digit wires. When the strand count $k$ is a power of two the digit circuit has no gates and the decoder reads index wires directly.

### 1.5 Stripes and chunk classes

`stripes`$(L)$ splits $L$ columns into $\lfloor L/w\rfloor$ **full stripes** of width $w$ plus one **partial
stripe** of width $z=2^s$ for every set bit $s$ of $L\bmod w$ (lowest first); a partial stripe has
$p(z)=\log_2(w/z)\ge1$. `classes`$(K,M)$ splits $K$ consecutive positions into $M$ chunks: $K\bmod M$ chunks
of width $\lfloor K/M\rfloor+1$ first, then the rest of width $\lfloor K/M\rfloor$. A **chunk class** is a set of
equal-width chunks of one axis (one width of `classes`).

### 1.6 Striped tile layout `CleanLayout` (closed forms)

A **tile** is a table of $2^b$ rows of $L$ bits, indexed by the masks $(\alpha_1,\dots,\alpha_t)$ of $t\in\{1,2\}$
chunks of widths $b_1\ge b_2$ (sorted descending, ties kept in the tile's stated order), $b=\sum b_i$. Every
tile used here has the **zero-row property** with minimum weight $\mu$: $\mu=1$: the row is identically 0 when
some $\alpha_i=0$; $\mu=2$ ($t=1$, $b\ge3$): the row is 0 when $|\alpha_1|<2$. Set
$\sigma=b_1-2$ if $\mu=2$, else $\sigma=\sum_i(b_i-1)$, and let the **live rows** number
$M_{\rm rows}=\prod_i(2^{b_i}-1)$ ($\mu=1$) or $2^{b_1}-1-b_1$ ($\mu=2$).

*Layout and answer circuit* (construction `cc.clean_striped_select`, one stripe at a time):

1. **Full stripe** ($z=w$): region of $2^b$ blocks, block $\alpha$ holding the stripe of row $\alpha$; one read
   at constant base plus the address formed by the $b$ mask wires. No gates.
2. **Dynamic partial stripe** ($p=p(z)\le\sigma$): choose $p$ *low* mask wires, taking the first
   $\min(\cdot,b_i-\mu)$ wires of chunk 1, then of chunk 2 (wire order inside a chunk is position order). The
   region has $2^{b-p}$ blocks; block $\beta$ (the remaining $b-p$ *high* wires) holds the $2^p$ rows sharing
   $\beta$, each as a $z$-bit record. One read addressed by the high wires. The record is selected by a
   NOT-free one-hot of the $p$ low wires: for $p=1$ the 3-gate multiplexer $a\oplus(\lambda\wedge(a\oplus b))$
   per bit, for $p\ge2$ flags from `build_decoder_full` and $\bigoplus_v(\text{flag}_v\wedge\text{rec}_v)$ per
   bit, $2^{p+1}-1$ gates per bit.
3. **Static partial stripe** ($p>\sigma$): only the $M_{\rm rows}$ live rows of the stripe are stored, in a
   shared static suffix; they are read by constant-address reads; selection by live-row flags
   (`build_decoder_nonzero` per chunk, products of the chunk flags for $t=2$, `build_decoder_diag` for
   $\mu=2$) and $\bigoplus(\text{flag}\wedge\text{rec})$: $2M_{\rm rows}-1$ gates per bit.

Decoders are built on mask wires and memoised, so a chunk's decoder is built once per server and shared by
all tiles and stripes using that chunk (a smaller full decoder on a prefix of a chunk's wires is a layer of a
larger one).

*Counts.* Accumulate over all tile classes (a class = `tile_count` tiles of identical shape) and stripes:

| quantity | full stripe | dynamic partial | static partial |
|---|---|---|---|
| storage | $w\,2^{b}$ | $z\,2^b$ | $z\,M_{\rm rows}$ |
| reads | 1 | 1 | — (static region: $\lceil H/w\rceil$ in total) |
| selection gates | 0 | $z(2^{p+1}-1)$ | $z(2M_{\rm rows}-1)$ |

with $H=\sum z\,M_{\rm rows}$ over all static stripes. Then $S=\sum{\rm storage}$,
$R=B=J+\lceil H/w\rceil$ ($J$ = number of dynamic reads), $U=Jw+H$, and $G_A^{\rm layout}=$ selection gates
$+$ per-tile extension gates $+$ decoder gates, where

- *multi-chunk dynamic extension* (per tile, $t=2$): if some dynamic stripe of the class has $p>\lambda_0:=\min
  (p,b_1-\mu)$, take the largest such $p^*$ (then $\lambda_0=b_1-\mu$): $2^{p^*+1}-2^{\lambda_0+1}$ gates
  ($=\operatorname{full}(p^*)$ if $\lambda_0=0$): the full decoder on $p^*$ wires extends chunk 1's
  $\lambda_0$-wire decoder by $p^*-\lambda_0$ doubling layers;
- *multi-chunk static flags* (per tile, $t=2$, if the class has a static stripe):
  $(2^{b_1}-1)(2^{b_2}-1)$ AND gates;
- *decoders*, per chunk class $g$ with `chunk_count` $c_g$: $c_g\cdot{\rm cost}_g$, where
  ${\rm cost}_g=\operatorname{nonzero}(b)=2^{b+1}-5$ ($b\ge2$; 0 for $b=1$) if some tile uses the class in a static
  stripe with $\mu=1$; else ${\rm diag}(b)+[\lambda_g=b-1]$ with ${\rm diag}(b)=2^{b+1}-b-6$ if some $\mu=2$ static
  stripe uses it; else $\operatorname{full}(\lambda_g)=2^{\lambda_g+1}-4$ ($\lambda_g\ge2$; 0 for
  $\lambda_g\le1$), $\lambda_g$ = the largest number of low wires a tile takes from a chunk of the class
  (`CleanLayout._note_chunk`, `decoder_gates`).

**Lemma 1.4 (layout).** (a) For every mask value the answer circuit outputs the $L$ bits of row $\alpha$ of the
tile. (b) $S$, $R$, $B=R$, $U$ are as stated and every read address is in range. (c) The selection gate counts
are exact, and the decoder counts are exact **provided every chunk of a class takes, in some tile, the class
maximum $\lambda_g$ of low wires** (or the class is static); this holds here because every tile has a single chunk, so each chunk's requirement is that of its class (§3.2).

*Proof.* (a) Full: the block addressed by $\alpha$ is row $\alpha$. Dynamic: the block addressed by the high wires
contains all rows agreeing on them, at in-block position given by the low wires, and the one-hot selection
returns that record. Static: the live-row flags are one-hot over the live rows when $\alpha$ is live and all 0
otherwise, when the row is 0 by the zero-row property; so $\bigoplus$ flag $\wedge$ rec is the row in both cases.
(b) Each dynamic region has $z\,2^b=w\,2^{b-p}$ bits, a multiple of $w$, so all regions and the static suffix
start on block boundaries; dynamic addresses are in their own regions (distinct per read), the static suffix is
read once block by block, so all addressed blocks are distinct: $B=R$. Every bit of a dynamic block feeds a
selection gate or is an answer/accumulation input, and every static bit feeds an AND: $U=Jw+H$ (positions past
$S$ in the last static block are not stored). (c) A $p$-bit one-hot selection with flags has $2^p$ ANDs and
$2^p-1$ XORs per bit ($p=1$: 3 gates); static selection $M_{\rm rows}$ ANDs and $M_{\rm rows}-1$ XORs. Decoder
sizes: `build_decoder_full` on $q\ge2$ wires has $4+8+\dots+2^q=2^{q+1}-4$ gates; `build_decoder_nonzero` on
$b\ge2$ wires is the full decoder on $b-1$ wires plus $2^{b}-1$ last-layer gates, $2^{b+1}-5$; `build_decoder_diag`
on $b\ge3$ wires is the full decoder on $b-2$ wires ($2^{b-1}-4$, or 0 if $b=3$, where the nonzero 2-bit decoder,
3 gates, is used), the penultimate layer without the all-zero flag ($2^{b-1}-1$ gates) and the last layer keeping
weight $\ge2$ ($2^{b-1}-1-(b-1)+2^{b-1}-1$ gates), total $2^{b+1}-b-6$; it contains every full decoder on $\le
b-2$ wires but not the $(b-1)$-wire one, which costs one more gate (the missing all-zero flag at layer $b-1$). The
nonzero decoder contains the full decoder on $b-1\ge\lambda_g$ wires. All these gates are distinct and live
(every flag selects a record of some stripe). The proviso makes "$c_g\times$ class maximum" equal to the sum of
the per-chunk decoders. ∎

**Lemma 1.5 (no stored zero row is dead).** Every stored bit is read on some execution and feeds a gate, read
address or output; no read output wire is constant over databases and masks.

*Proof.* Static stripes store live rows only. In a dynamic stripe each chunk keeps at least $\mu$ high wires
($\le b_i-\mu$ low wires are taken), so for every in-block position (low-wire value) some high-wire value makes
the row live ($\mu=1$: set one high wire of each chunk whose low part is 0; $\mu=2$: two high wires); hence
every read-output wire carries database-dependent values on some execution. Full stripes: the read output
at mask $\alpha$ is row $\alpha$, live for some $\alpha$. ∎

---

## 2. Masks and flips

A **masked one-hot query** for a coordinate $c\in[0,K)$: the client draws $K$ coins $s\in\{0,1\}^K$, sends
$s$ to server 0 and $s\oplus e$ to server 1, $e$ the one-hot of $c$ (§1.4). Cost: the decoder (§1.4) plus
$K$ XORs (one per flipped position, none folds since $e[v]$ and $s_v$ are distinct non-constant wires).
Server 1's message $s\oplus e$ is uniform on $\{0,1\}^K$ for every fixed $c$, exactly as server 0's.

**Short coding** ($K\ge3$): only positions $1,\dots,K-1$ are sent; position 0 of server $b$'s mask is completed
by the server so that the full mask has weight parity $K+b$:
$y_0=\bigoplus_{j=1}^{K-1}y_j\oplus[(K+b)\text{ odd}]$, costing $K-2$ gates (an XOR chain over $K-1$ bits whose last
gate is XOR or XNOR). The client's full masks are $s$ with $s_0$ fixed by parity $K$ (it draws $K-1$ coins) and
$s\oplus e$, whose parity is $K+1$; flipping one coordinate changes parity, so server 1's completion equals
$(s\oplus e)_0$ for every $c$, including $c=0$. The client omits the flip of position 0: $K-1$ XORs.
Each transmitted vector is uniform on $\{0,1\}^{K-1}$ independently of $c$.

---

## 3. The scheme

$n_0=kK$. The index $i\in[0,n_0)$ is read as $i=u+k\,c$: strand $u\in[0,k)$ (code parameter `lanes`: $k$ interleaved rows
answered with one shared query) and coordinate $c\in[0,K)$; the database is $x_{u,c}$.

### 3.1 Query

1. Digits $(u,c)$ by `cdg_digits` with fields $(k,K)$, modes `[None, 'reduced']` (§1.3); $u$ is not decoded.
2. The one-hot $e$ of $c$ by the reduced decoder (§1.4): letter 0 is used neither by a flip nor by reconstruction.
3. Short coding (§2): coins $s_1..s_{K-1}$; server 0 receives $s$, server 1 receives $(s\oplus e)_{1..K-1}$ ($K-1$
   XORs). Server $b$ completes $y_0$ so that $y$ has weight parity $K+b$ ($K-2$ gates); then $y^{(0)}=s$ (with $s_0$ fixed
   by parity $K$) and $y^{(1)}=y^{(0)}\oplus e$ on all $K$ positions.

### 3.2 Data structure and answer

The $K$ positions are split into $M$ chunks by `classes`$(K,M)$. For each chunk $\Gamma$ (width $b$) both servers store a
**tile** of $2^b$ rows of $L=k$ bits: row $\alpha\in\{0,1\}^\Gamma$ holds, for every strand $u$,
$$T_\Gamma(\alpha)[u]=\bigoplus_{c\in\Gamma}x_{u,c}\,\alpha[c].$$
The answer is $A(y)[u]=\bigoplus_\Gamma T_\Gamma(y|_\Gamma)[u]=\bigoplus_cx_{u,c}y_c$: one row per tile, XORed over the $M$
tiles ($(M-1)k$ gates), $C_a=k$. Layout: `CleanLayout` (§1.6) with $\mu=1$ (row 0 is identically zero), one chunk per
tile, group key (axis 0, class); in `tensor_plan` terms the decoded set is $\emptyset$, the only root, with closed axis
$\{0\}$, and there is no contraction.

### 3.3 Preprocessing

Every stored bit is a parity $\bigoplus_{c\in G}x_{u,c}$ over the support $G$ of a row in one chunk. Empty $G$ is the
written constant 0, singletons are database bits; every other support is the XOR of the parity of $G$ without its first
element and that element (memoised), one gate each, distinct supports giving distinct gates. Hence
$$G_P=k\,(\mathcal A-K),\qquad \mathcal A=\sum_{\text{chunks}}(2^b-1)\qquad(\texttt{setup\_rect}).$$

### 3.4 Reconstruction, correctness, privacy

The client XORs the two answers per strand ($k$ gates) and selects strand $u$ with a binary multiplexer tree on $u$
($3(k-1)$ gates): $G_R=4k-3$.

*Correctness.* $A(y^{(0)})[u]\oplus A(y^{(1)})[u]=\bigoplus_cx_{u,c}e_c=x_{u,c}$ (Lemma 1.4 for the reads, Lemma 1.2 and 1.3
for the digits and the one-hot, §2 for the completion); the multiplexer returns strand $u$. *Privacy.* Each server
receives a uniform vector of $\{0,1\}^{K-1}$ for every index (§2); servers use no coins. ∎

### 3.5 Exact costs (both servers identical)

| quantity | value | kind |
|---|---|---|
| $C_q$, $C_a$ | $K-1$, $k$ | — |
| $S$, $R=B$, $U$ | `CleanLayout` totals over the $M$ tiles (§1.6) | closed form |
| $G_P$ | $k(\mathcal A-K)$ | closed form |
| $G_A$ | $(M-1)k+G_A^{\rm tab}+(K-2)$ ($G_A^{\rm tab}$ = `CleanLayout` gate total) | closed form |
| $G_Q$ | `digit_query_gates`$((k,K),[\text{None},\text{reduced}])+(K-1)$ $=\lvert$`cdg_digits`$\rvert+$`cdg_decode_size`$(K,\text{reduced})+(K-1)$ | digits procedure-defined; decoder and flips closed form |
| $G_R$ | $4k-3$ | closed form |

Every gate named feeds an answer bit, a stored bit or the output bit, and no operand is constant. ∎

---

## 4. No padding at the listed points (rules §5, full arbitrary-wire standard)

**Standard.** Every claim in this section is proved under the **full rules §5 kind-3 standard**: no counted gate $g$ of
any circuit in any stage (query, preprocessing, server answer, or reconstruction) can be replaced by $0$, $1$, either of
its own inputs, or **any non-descendant existing wire $w$ or its negation $\neg w$**, without changing at least one output
on some valid execution (and there are zero standalone absorbable NOT gates: every builder absorbs polarities, §1.1).
A *valid execution* is an index $i\in[0,kK)$, coins $s\in\{0,1\}^{K-1}$, and database $x\in\{0,1\}^{kK}$ for query and
reconstruction; a query vector $y\in\{0,1\}^{K-1}$ (all $2^{K-1}$ occur uniformly, §2) and database $x\in\{0,1\}^{kK}$ for
each server's answer circuit; and a database $x\in\{0,1\}^{kK}$ for preprocessing.

The claims below hold for every parameter tuple in the full-stripe power-of-two-$k$ sub-family $K\ge 5$, $2\le M\le K$,
$k=2^a w$ ($a\ge 0$), which includes all 5 declared native points of this package at $n=10^9$ ($K=30{,}518$, $k=w=32{,}768$).

**Kind 1 (unused stored bits).** All stripes are full ($w\mid k$): tile row $\alpha$ is $k/w$ whole blocks; each block is
read when the chunk's mask equals $\alpha$ (masks are uniform, so every value occurs) and every bit then enters the
accumulation XOR. Regions are block-aligned multiples of $w$; no headers, gaps or tails. See §4.1.

**Kind 2 (message bits).** Each query bit is a uniform coin $s_v$ (server 0) or $s_v\oplus e_v$ (server 1), independent
across coordinates and read by the server as a block-address wire and a completion-chain input; no two query bits are equal
on every execution. Each answer bit (strand $u$) is consumed by reconstruction when the index lies in strand $u$, and
distinct strands depend on disjoint database rows, so no two answer bits are equal on every execution.

**Kind 4.** $B=R$ (Lemma 1.4(b)). **Kind 5.** None: the scheme is perfect.

**Lemma R0 (flip) and Lemma R1 (classes).** Let $E_g$ be the valid executions on which flipping $g$ alone changes some
output. (R0) If $f$ is not a descendant of $g$ and $f(e)\ne g(e)$ for some $e\in E_g$, then $g\leftarrow f$ changes an
output. (R1) If $C\subseteq E_g$ is a class of valid executions on which $g$ is constant while $w$ takes both $0$ and $1$
(or vice versa), then both $g\leftarrow w$ and $g\leftarrow\neg w$ fail. *Proof.* Immediate from evaluating the replaced
circuit on the disagreeing execution of $C$. ∎

---

### 4.0 Kind 3, query side (0 digit gates + reduced decoder + flips)

Since $k=2^a w$ is a power of two, `cdg_digits` has **0 gates** (pure wiring: $u=i[0:\log_2 k]$, $c=i[\log_2 k:\log_2 k + W]$).
The query circuit's wires are therefore exclusively: (i) the index wires ($u$-bits and $c$-bits), (ii) the $K-1$ independent
coins $s_1,\dots,s_{K-1}$, (iii) the reduced decoder's internal nodes $N(u,t)$ and outputs $e_1,\dots,e_{K-1}$ (§1.4), and
(iv) the $K-1$ flip outputs $y_v=s_v\oplus e_v$.

**Lemma 4.1 (reduced decoder, full arbitrary-wire standard).** For $K\ge 5$ and full-product capacity $kK$ with $k$ a power
of two, no gate $g$ of the reduced decoder (§1.4) can be replaced by $0$, $1$, or any non-descendant wire $w$ or $\neg w$
of the query circuit.

*Proof.* (E0) For every valid digit $c\in[0,K)$, the raised outputs are exactly $\{c\}\setminus\{0\}$, and every output $e_v$
($v\ge 1$) enters a primary output flip $y_v=s_v\oplus e_v$. (E1) Consequently, for every output gate $e_v$ and every internal
node $N(u,t)$ with $u\ne 0$, flipping $g$ changes a present output on **every** valid digit $c\in[0,K)$: if $N(u,t)=1$ it
lowers leaf $L_{c\bmod h}$ and hence the present letter $c$; if $N(u,t)=0$ it raises leaf $L_{v^*}$ ($v^*$ obtained from
$c\bmod h$ by replacing its low $t+1$ bits with $u\ne 0$), raising a present letter $\ne c$. For an index-0 node $N(0,t)$
($1\le t\le W-2$, where $L_0=N(0,W-2)$ is built only when $r>h/2$), flipping $N(0,t)$ changes a present letter whenever
$c\ge 2^{t+1}$ (for $t\le W-3$, leaf $2^{t+1}m$ is nonzero and present; for $L_0$ when $r>h/2$, $E_{L_0}=\{c\in[h,K)\}$
since $L_0$ feeds only $e_h=L_0\wedge\tau$, where $c=h$ gives $L_0=1$, $c=h+1$ gives $L_0=0$, and $c=h+h/2<K$ separates
$L_0$ from its parent $N(0,W-3)$).

Now let $w$ be any non-descendant wire of the query circuit (or constant $0,1$):
- *Constants $0,1$:* $g$ takes both $0$ and $1$ on $E_g$ (for $u\ne 0$: $c=u$ vs $c=u\oplus 1$; for $N(0,t)$ with $t\le W-3$:
  $c=2^{t+1}$ vs $c=2^{t+1}+1$; for $L_0$ with $r>h/2$: $c=h$ vs $c=h+1$; for outputs $e_v$: $c=v$ vs $c=v'$).
- *Coins $s_v$ and flips $y_v$:* on any class with fixed index $(u,c)\in E_g$, $g$ is constant while every coin and every
  flip takes both $0$ and $1$; apply Lemma R1.
- *Strand bits $u_r$:* by full-product capacity $kK$, $u$ is independent of $c$; holding $u$ fixed while varying $c\in E_g$
  makes $g$ take both $0$ and $1$ while $u_r$ is constant; apply Lemma R1.
- *Coordinate bits $c_r$ and other non-descendant decoder nodes/outputs:* every such wire is a function of $c$ alone.
  - On $E_g=[0,K)$ (every output $e_v$ and every node $N(u,t)$ with $u\ne 0$): $g$ is a conjunction of $t+1\ge 2$ literals
    (for $N(u,t)$) or a singleton $\{v\}$ (for $e_v$). Every single coordinate bit $c_r$ takes value $1$ on at least
    $\min(r, h/2)$ digits with both values of any other bit, so $c_r$ and $\neg c_r$ disagree with $g$ on $[0,K)$. Any two
    distinct nodes $N(u,t)\ne N(u',t')$ (non-descendant) or outputs $e_v\ne e_{v'}$ have distinct indicator sets on $[0,K)$
    and cannot be complements (each node has $\le K/4$ ones for $t\ge 1$, and $K\ge 5$ implies two sets of size $\le K/4$
    cannot sum to $K$; for $e_v=\{v\}$ vs $L_v=\{v,h+v\}$, $c=h+v<K$ separates them).
  - On $E_{N(0,t)}=\{c\in[0,K): c\ge 2^{t+1}\}$ ($1\le t\le W-3$): $N(0,t)$ is $1$ on $\{m 2^{t+1}: m\ge 1\}$ (cardinality
    $\ge 1$ and $\le \lfloor(K-1)/2^{t+1}\rfloor < |E_g|/2$), which is a conjunction of $t+1\ge 2$ negative literals on
    $c_0..c_t$. Any coordinate bit $c_r$, any other node $N(u',t')$, or any output $e_v$ either has a different set of low
    bits on $[2^{t+1},K)$ or restricts higher bits (separating it from $N(0,t)$ and $\neg N(0,t)$ on $E_g$).
  - On $E_{L_0}=[h,K)$ (when $r>h/2$, $L_0=N(0,W-2)$): $L_0$ is $1$ only at $c=h$ (cardinality $1$ on $[h,K)$, where
    $|[h,K)|=r>h/2\ge 4$). Every single bit $c_r$ ($r\le W-2$) has at least $2$ zeros and at least $1$ one on $[h,K)$
    (and $c_{W-1}\equiv 1$ on $[h,K)$ is constant). Every non-descendant node $N(u',t')$ with $t'\le W-3$ either vanishes at
    $c=h$ (if $u'\ne 0$) or equals $1$ at BOTH $c=h$ and $c=h+2^{t'+1}\le h+h/2 < K$ (since $r>h/2$!). Every other leaf
    $L_{v'}$ ($v'\ne 0$) vanishes at $c=h$, and every non-descendant output $e_{v'}$ ($v'\ne h$, since $e_h$ is a descendant
    of $L_0$) vanishes at $c=h$; none is the complement of $\{h\}$ because $|[h,K)|=r\ge 5$ while every leaf/output has
    at most $1$ one on $[h,K)$.

**Executed real-size verification.** In addition to the analytic proof above, `costs.py` (`part: certify`, executed in
`initial_inputs` without `sys.settrace`) builds the exact $61{,}031$-gate reduced decoder for $K=30{,}518$ and exhaustively evaluates every wire
over all $30{,}518$ valid digits, confirming `dups = 0` across all $61{,}046$ wires (`15` inputs + `61,031` gates, up to
complement) and running exact bit-sliced ODC propagation on all $13$ index-0 nodes $N(0,1..13)$ against all $61{,}048$
non-descendant wires (`flagged = 0`). ∎

**Lemma 4.2 (flips, full arbitrary-wire standard).** For every flip $y_v=s_v\oplus e_v$ ($1\le v\le K-1$), $y_v$ is a
primary output ($E_{y_v}$ is all valid executions) and coin $s_v$ appears nowhere else in the query circuit. Fixing the
index and all other coins, $y_v$ takes both $0$ and $1$ while every non-descendant wire $w\ne s_v$ is constant (Lemma R1).
Against $s_v$ and $\neg s_v$, varying $c$ flips $e_v$ between $0$ and $1$ while $s_v$ is fixed. ∎

---

### 4.1 Kind 3, preprocessing (full arbitrary-wire standard)

**Lemma 4.5 (preprocessing, full arbitrary-wire standard).** No gate of the preprocessing circuit (`setup_rect`, §3.3) can
be replaced by $0$, $1$, or any non-descendant wire $w$ or $\neg w$.

*Proof.* Every preprocessing gate $g$ computes a subset parity $T_\Gamma(\alpha)[u]=\bigoplus_{c\in S_g}x_{u,c}$ for a
strand $u\in[0,k)$, a chunk $\Gamma$, and a support $S_g\subseteq\Gamma$ of size $|S_g|\ge 2$, and is written directly to
storage as a primary output of preprocessing (used by the server on every execution where the chunk mask equals $\alpha$,
Kind 1). Thus $E_g$ is **all** $2^{kK}$ databases. Every wire $w$ of the preprocessing circuit is a linear form
$\bigoplus_{(u',c')\in S_w}x_{u',c'}$ over $\mathbb F_2$: database input wires have $|S_w|=1$, constants have $S_w=\emptyset$,
and every other preprocessing gate has a distinct memoized key $(u',S_w)\ne(u,S_g)$ (§3.3). For any $w\ne g$, pick
$(u^*,c^*)\in S_g\triangle S_w$; on the unit database $x_{u^*,c^*}=1$ (all other bits $0$), $g(x)\ne w(x)$, refuting
$g\leftarrow w$. For any complement $\neg w$, on the all-zero database $x=0$, $g(0)=0\ne 1=\neg w(0)$, refuting
$g\leftarrow\neg w$ (and similarly $g(0)=0$ refutes $1$, while a unit database in $S_g$ refutes $0$). ∎

---

### 4.2 Kind 3, servers (full arbitrary-wire standard)

**Lemma 4.4 (servers, full arbitrary-wire standard, all stripes full).** *Premise, verified for every declared point inside
`costs.py` (`part: certify`) and by `certificates/layout_check.py`:* $w\mid k$, so every stripe is full (`CleanLayout`
builds zero selection gates, chunk decoders, or flags), and the tensor plan has a single root. Under this premise, every
server gate is either an accumulation XOR ($p'=p\oplus\rho$) or a mask-completion chain gate ($g_j=y_1\oplus\dots\oplus y_j$
for $2\le j\le K-1$, with final parity constant $\oplus[(K+b)\text{ odd}]$ at $j=K-1$), and no gate can be replaced by
$0$, $1$, or any non-descendant wire $w$ or $\neg w$.

*Proof.*
- *Accumulation XORs:* Let $g=p\oplus\rho$ accumulate tile $\Gamma_r$ ($r\ge 1$) into the running sum of chunks
  $\Gamma_0,\dots,\Gamma_{r-1}$ at strand $u$. Since the accumulation chain is a linear XOR tree into answer bit $u$,
  $E_g$ is **all** valid executions $(y,x)$.
  - Against constants $0,1$ and any mask/completion wire $w$ (independent of $x$): fix masks $y$ with at least one $1$ in
    $\Gamma_r$; then $g$ is a non-zero linear form in $x$ (taking both $0$ and $1$ over databases) while $w$ is constant
    (Lemma R1).
  - Against any non-descendant database-dependent wire $w$ (a read output wire or another accumulation XOR): fix masks $y$
    so that **every** chunk $\Gamma_0,\dots,\Gamma_{M-1}$ is non-zero (possible since $M\ge 2$ and $y_1,\dots,y_{K-1}$ are
    free; adjust $y_0$ via $y$ if needed). Under this fixed $y$, every read output wire has database support inside a single
    chunk of a single strand, and every accumulation gate at strand $u'$ summing chunks $0..r'$ has support spanning chunks
    $0..r'$ of strand $u'$. Since $(u', r')\ne (u, r)$ for every non-descendant accumulation wire (and $r\ge 1$ separates
    $g$ from every single-chunk read wire), $S_g(y)\ne S_w(y)$, so a unit database in $S_g(y)\triangle S_w(y)$ separates
    $g$ from $w$, and the all-zero database $x=0$ (which lies in $E_g$) separates $g$ from $\neg w$ since $g(0)=0\ne 1=\neg w(0)$.
- *Mask-completion chain:* Let $g_j$ ($2\le j\le K-1$) be the $j$-th prefix parity of $(y_1,\dots,y_{K-1})$ feeding $y_0$
  (the address bit of chunk $\Gamma_0$). Fix the single-bit database $x^*$ with $x^*_{u,0}=1$ and all other database bits $0$.
  Under $x^*$, flipping $g_j$ flips $y_0$, which flips $T_{\Gamma_0}(y|_{\Gamma_0})[u]$ and therefore flips answer bit $u$
  on **every** coin vector $y\in\{0,1\}^{K-1}$; hence $\{(y, x^*): y\in\{0,1\}^{K-1}\}\subseteq E_{g_j}$.
  - Against constants $0,1$, input query bits $y_m$, and other non-descendant completion gates $g_{j'}$ ($j'<j$): on
    $x^*$, all $2^{K-1}$ coin vectors lie in $E_{g_j}$, and $g_j$ is an affine parity of $j\ge 2$ independent coins
    $y_1,\dots,y_j$, distinct from constants, single coins, and shorter prefix parities $g_{j'}$ (and their complements).
  - Against any non-descendant database-dependent wire $w$ (any read output wire or accumulation wire not downstream of
    $y_0$): on the single-bit database $x^*$ ($x^*_{u,0}=1$, all other bits $0$), every read output wire of any chunk
    $\Gamma\ne\Gamma_0$ or any strand $u'\ne u$ is identically $0$, and every accumulation wire not downstream of chunk
    $\Gamma_0$ on strand $u$ is identically $0$. (Every read output of $\Gamma_0$ on strand $u$ and every accumulation wire
    incorporating $\Gamma_0$ on strand $u$ is a **descendant** of $g_j$, hence excluded.) Thus on
    $\{(y,x^*): y\in\{0,1\}^{K-1}\}\subseteq E_{g_j}$, $w\equiv 0$ is constant while $g_j$ takes both $0$ and $1$; Lemma R1
    refutes both $w$ and $\neg w$. ∎

---

### 4.3 Kind 3, reconstruction (full arbitrary-wire standard)

**Lemma 4.3 (reconstruction, full arbitrary-wire standard).** The reconstruction gates are the $k$ answer XORs
$c_l=a^0_l\oplus a^1_l$ and the $3(k-1)$ gates of the strand multiplexer tree on $u$ (each node $v$ selecting between left
subtree $L$ and right subtree $R$ via bit $\sigma=u_t$: $d=L\oplus R$, $p=\sigma\wedge d$, $m=L\oplus p$). For $K\ge 5$,
no reconstruction gate can be replaced by $0$, $1$, or any non-descendant wire $w$ or $\neg w$.

*Proof.*
- *Answer XOR $c_l=a^0_l\oplus a^1_l$:* On every execution with strand $u=l$, $c_l$ passes directly to the output ($E_{c_l}$
  includes all executions with $u=l$, arbitrary $c,s,x$) and equals $x_{l,c}$ (correctness).
  - Against constants $0,1$ and strand bits $u_t$ (independent of $x$): fixing $u=l,c,s$ and varying $x_{l,c}$ makes $c_l$
    take both $0$ and $1$ while $u_t$ is constant (Lemma R1).
  - Against any answer bit $a^b_{l'}$ ($b\in\{0,1\}$, any $l'$): pick $c'\ne c$ (exists since $K\ge 5$) and set $x_{l',c'}=1$,
    all other bits $0$; then $c_l=0$ is constant while $a^b_{l'}=y^{(b)}_{c'}$ takes both $0$ and $1$ as the coins vary
    (Lemma R1).
  - Against any other $c_{l'}$ ($l'\ne l$) or any non-descendant multiplexer gate $w$ (in a disjoint subtree): for fixed
    $u=l,c,s$, every such wire is a linear form in $\{x_{l'',c}: l''\ne l\}$ with zero constant term, disjoint from
    $S_{c_l}=\{(l,c)\}$. A unit database at $x_{l,c}=1$ separates $c_l$ from $w$, and $x=0$ (in $E_{c_l}$) separates $c_l$
    from $\neg w$.
- *Multiplexer node $v$ ($d=L\oplus R$, $p=\sigma\wedge d$, $m=L\oplus p$ with select bit $\sigma=u_t$):* For any execution
  with strand $u$ in $v$'s subtree, $m$ and $p$ are observable on all such executions, and $d$ is observable whenever
  $\sigma=1$. Fix $(u,c,s)$ in $v$'s subtree (with $\sigma=1$ for $d$ and $p$); then $L=x_{l_L,c}$ and $R=x_{l_R,c}$ are
  distinct single database bits ($l_L\in L$-subtree, $l_R\in R$-subtree).
  - Against constants $0,1$ and strand bits $u_{t'}$: $d, p$ (at $\sigma=1$), and $m$ are non-zero linear forms in $x$,
    taking both $0$ and $1$ while $u_{t'}$ is constant (Lemma R1).
  - Against any answer bit $a^b_{l'}$: with $x_{l',c'}=1$ for $c'\ne c$ (all other bits $0$), $d,p,m$ are identically $0$
    while $a^b_{l'}=y^{(b)}_{c'}$ takes both $0$ and $1$ as coins vary (Lemma R1).
  - Against any non-descendant $c_{l'}$ or multiplexer gate $w$: at $x=0$ (in $E_g$), $g(0)=w(0)=0$, refuting $\neg w$.
    For $w$ itself:
    - $d=x_{l_L,c}\oplus x_{l_R,c}$ has database support $\{(l_L,c),(l_R,c)\}$ of size $2$, distinct from every single-bit
      wire ($c_{l'}, m'$) and every other non-descendant $d', p'$ (which lie either in disjoint subtrees or strictly inside
      $L$ or $R$, so their supports contain at most one of $l_L, l_R$).
    - $p=\sigma\wedge(x_{l_L,c}\oplus x_{l_R,c})$: at $\sigma=1$, has support $\{(l_L,c),(l_R,c)\}$ separating it from every
      wire except $d$; at $\sigma=0$ (still in $E_p$!), $p=0$ while $d=x_{l_L,c}\oplus x_{l_R,c}$ takes both $0$ and $1$,
      separating $p$ from $d$.
    - $m=x_{l_R,c}$ at $\sigma=1$ and $x_{l_L,c}$ at $\sigma=0$ (both in $E_m$): at $\sigma=1$, separated from every wire
      whose support is not $\{(l_R,c)\}$ (including $L=x_{l_L,c}$, all $d',p'$, and all $c_{l'}$ for $l'\ne l_R$); at
      $\sigma=0$, $m=x_{l_L,c}$ is separated from $R=x_{l_R,c}$ and $c_{l_R}$. ∎

---

### 4.4 Evidence per listed point ($n = 10^9$)

| point (size, id) | $(K,M,k)$ | digit circuit | reduced decoder | flips | preprocessing | server answer | reconstruction |
|---|---|---|---|---|---|---|---|
| $10^{9}$ p01 | (30,518, 1,454, 32,768) | 0 gates ($k=2^{15}$; executed check) | Lemma 4.1 + executed exhaustive 30,518-digit check | Lemma 4.2 | Lemma 4.5 | Lemma 4.4 + executed layout check | Lemma 4.3 |
| $10^{9}$ p02 | (30,518, 2,671, 32,768) | 0 gates ($k=2^{15}$; executed check) | Lemma 4.1 + executed exhaustive 30,518-digit check | Lemma 4.2 | Lemma 4.5 | Lemma 4.4 + executed layout check | Lemma 4.3 |
| $10^{9}$ p03 | (30,518, 3,338, 32,768) | 0 gates ($k=2^{15}$; executed check) | Lemma 4.1 + executed exhaustive 30,518-digit check | Lemma 4.2 | Lemma 4.5 | Lemma 4.4 + executed layout check | Lemma 4.3 |
| $10^{9}$ p04 | (30,518, 4,578, 32,768) | 0 gates ($k=2^{15}$; executed check) | Lemma 4.1 + executed exhaustive 30,518-digit check | Lemma 4.2 | Lemma 4.5 | Lemma 4.4 + executed layout check | Lemma 4.3 |
| $10^{9}$ p05 | (30,518, 7,630, 32,768) | 0 gates ($k=2^{15}$; executed check) | Lemma 4.1 + executed exhaustive 30,518-digit check | Lemma 4.2 | Lemma 4.5 | Lemma 4.4 + executed layout check | Lemma 4.3 |

*Small-case full-mode mechanical confirmation.* Full-mode scans (`odc_scan.py`, every gate against $\{0,1,a,\neg a,b,\neg b\}$
and every non-descendant existing wire and its negation) of the built reconstruction and both servers of small matrix
instances found zero removable gates: $(K)=(5), M=2, k=2$ ($r=1$) over all $1{,}024$ databases; $(K)=(10), M=3, k=2$
(drop0) over the zero database, $20$ unit databases, and $200$ random databases; and the isolated reduced decoder exhaustively
over every digit for $K=3..159$.

### 4.5 Stored blocks that are zero for every database

In the full-stripe tables, the row of a tile for local mask $\alpha$ is identically zero when $\alpha=0$ (zero-row property,
§1.6), so each tile stores the $k/w$ blocks of row $0$, whose contents are the same for every database. **They are not
padding:** rules §5 item 1 concerns stored bits that no execution uses, and each such block is read whenever the chunk's
mask is 0 (the masks are uniform coins, so this occurs) and every one of its $w$ bits then feeds the tile-accumulation
XOR; they count in $U$. For reference, removing them would cost answer gates: with no stored zero block, a read whose
chunk mask is 0 returns database-dependent bits whose contribution must be zero, so each of its $w$ bits needs a gate
that sees the mask condition, at least $w$ gates per read node; the read address is now the raw mask (no gate).

| point (size, id) | $(K,M,k)$ | tiles | reads $R$ | zero blocks | $w\cdot R$ |
|---|---|---:|---:|---:|---:|
| $10^{9}$ p01 | (30,518, 1,454, 32,768) | 1,454 | 1,454 | 1,454 | 47,644,672 |
| $10^{9}$ p02 | (30,518, 2,671, 32,768) | 2,671 | 2,671 | 2,671 | 87,523,328 |
| $10^{9}$ p03 | (30,518, 3,338, 32,768) | 3,338 | 3,338 | 3,338 | 109,379,584 |
| $10^{9}$ p04 | (30,518, 4,578, 32,768) | 4,578 | 4,578 | 4,578 | 150,011,904 |
| $10^{9}$ p05 | (30,518, 7,630, 32,768) | 7,630 | 7,630 | 7,630 | 250,019,840 |

---

## 5. Small-case tests and branch coverage (rules §8.5)

`costs.small_case_test()` builds the whole protocol at gate level for small parameters (preprocessing with the memoised
parities, both answer circuits with reads through `clean_striped_select`, the query with `cdg_digits`, the reduced
`cdg_decode` and flips, the reconstruction), evaluates it on every valid index and every coin vector on several
databases, checks the output bit, privacy (server 1's query XOR the coins is a fixed function of the index), and every
claimed quantity against the built circuits; `_check_cdg_exhaustive` checks `digit_query_gates` against the built
composition and every indicator on every index.

The size run of `costs.py` (its stdin/stdout entrypoint in mode `size`) prints, for every native point, the conversion kind
used at $n = 10^9$ and the five scores $W$, $S$, $C$, $L$, $P$, checked against the protected checker
`depir_point`. The real-size all-wire padding certification (§4: 0 digit gates, full-stripe layout check, and exhaustive
30,518-digit reduced-decoder ODC check) runs automatically inside `small_case_test` (`part: certify`) as a Python-version-stable executed
initial run (no `sys.settrace` dependency).

Coverage of the code that computes the listed points' counts (arcs executed when evaluating the listed points, all
fired by the small-case test), per package: $10^9$ and $10^{10}$: 299/299; $10^{12}$, $10^{15}$, $10^{18}$: 583/583;
$10^{13}$, $10^{16}$: 585/585 (the packages with non-power-of-two $k$ run the divider and the template pruning; $10^{13}$
and $10^{16}$ reach two more branches of the step builder). Per function (covered/listed arcs):

| function | $10^9$, $10^{10}$ | $10^{12}$, $10^{15}$, $10^{18}$ | $10^{13}$, $10^{16}$ |
|---|---:|---:|---:|
| `Circuit.__init__` | 4/4 | 4/4 | 4/4 |
| `Circuit.gate` | — | 17/17 | 17/17 |
| `Circuit.input` | 5/5 | 5/5 | 5/5 |
| `Circuit.size` | 11/11 | 15/15 | 15/15 |
| `Circuit.size.<locals>.<genexpr>` | 3/3 | 3/3 | 3/3 |
| `Circuit.size.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `CleanLayout.__init__` | 7/7 | 7/7 | 7/7 |
| `CleanLayout.add_tile_class` | 18/18 | 18/18 | 18/18 |
| `CleanLayout.add_tile_class.<locals>.<genexpr>` | 2/2 | 2/2 | 2/2 |
| `CleanLayout.add_tile_class.<locals>.<lambda>` | 2/2 | 2/2 | 2/2 |
| `CleanLayout.decoder_gates` | 4/4 | 4/4 | 4/4 |
| `CleanLayout.finish` | 4/4 | 4/4 | 4/4 |
| `_Namespace.__getattr__` | 3/3 | 3/3 | 3/3 |
| `axis_product` | 2/2 | 2/2 | 2/2 |
| `axis_product.<locals>.<genexpr>` | 2/2 | 2/2 | 2/2 |
| `ceil_div` | 2/2 | 2/2 | 2/2 |
| `classes` | 4/4 | 4/4 | 4/4 |
| `clean_digits.IR.XOR` | — | 2/2 | 2/2 |
| `clean_digits.IR.__init__` | 4/4 | 4/4 | 4/4 |
| `clean_digits.IR.g` | — | 31/31 | 31/31 |
| `clean_digits._build_step` | — | 27/27 | 29/29 |
| `clean_digits._count` | 4/4 | 4/4 | 4/4 |
| `clean_digits._count.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `clean_digits._digits_ir` | 15/15 | 15/15 | 15/15 |
| `clean_digits._divide` | 4/4 | 30/30 | 30/30 |
| `clean_digits._emit` | 24/24 | 48/48 | 48/48 |
| `clean_digits._emit.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `clean_digits._emit.<locals>.<setcomp>` | 2/2 | 2/2 | 2/2 |
| `clean_digits._eval` | — | 17/17 | 17/17 |
| `clean_digits._input_vectors` | — | 15/15 | 15/15 |
| `clean_digits._instantiate` | — | 7/7 | 7/7 |
| `clean_digits._instantiate.<locals>.<listcomp>` | — | 3/3 | 3/3 |
| `clean_digits._instantiate.<locals>.lit_of` | — | 4/4 | 4/4 |
| `clean_digits._lv` | — | 6/6 | 6/6 |
| `clean_digits._or_range` | — | 2/2 | 2/2 |
| `clean_digits.ceil_div` | 2/2 | 2/2 | 2/2 |
| `clean_digits.decode_size` | 11/11 | 11/11 | 11/11 |
| `clean_digits.digits` | 19/19 | 19/19 | 19/19 |
| `clean_digits.digits.<locals>.<listcomp>` | 5/5 | 5/5 | 5/5 |
| `clean_digits.digits_size` | 5/5 | 5/5 | 5/5 |
| `clean_digits.digits_size.<locals>.f` | 3/3 | 3/3 | 3/3 |
| `clean_digits.digits_size.<locals>.f.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `clean_digits.effective_sizes` | 7/7 | 7/7 | 7/7 |
| `clean_digits.prune_exact` | — | 84/84 | 84/84 |
| `clean_digits.prune_exact.<locals>.<listcomp>` | — | 3/3 | 3/3 |
| `clean_digits.step_template` | — | 9/9 | 9/9 |
| `clean_digits.step_template.<locals>.<listcomp>` | — | 3/3 | 3/3 |
| `clean_digits.width` | 2/2 | 2/2 | 2/2 |
| `digit_query_gates` | 13/13 | 13/13 | 13/13 |
| `digit_query_gates.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `generators` | 2/2 | 2/2 | 2/2 |
| `generators.<locals>.<genexpr>` | 2/2 | 2/2 | 2/2 |
| `inverse` | 2/2 | 2/2 | 2/2 |
| `inverse.<locals>.<genexpr>` | 3/3 | 3/3 | 3/3 |
| `point` | 4/4 | 4/4 | 4/4 |
| `rect_tables` | 24/24 | 24/24 | 24/24 |
| `rect_tables.<locals>.<genexpr>` | 2/2 | 2/2 | 2/2 |
| `rect_tables.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `server` | 2/2 | 2/2 | 2/2 |
| `setup_rect` | 6/6 | 6/6 | 6/6 |
| `setup_rect.<locals>.<genexpr>` | 7/7 | 7/7 | 7/7 |
| `setup_rect.<locals>.<genexpr>.<genexpr>` | 3/3 | 3/3 | 3/3 |
| `setup_rect.<locals>.<listcomp>` | 3/3 | 3/3 | 3/3 |
| `stripes_of` | 6/6 | 6/6 | 6/6 |
| `subsets` | 2/2 | 2/2 | 2/2 |
| `tensor_plan` | 17/17 | 17/17 | 17/17 |
| `tensor_plan.<locals>.<genexpr>` | 3/3 | 3/3 | 3/3 |

---

## 6. Relation to published constructions, and what is new

References: [CGKS] Chor, Goldreich, Kushilevitz, Sudan, *Private Information Retrieval*, FOCS 1995; J. ACM 45(6), 1998.
[BIM] Beimel, Ishai, Malkin, *Reducing the Servers' Computation in Private Information Retrieval: PIR with
Preprocessing*, CRYPTO 2000; J. Cryptology 17(2), 2004.

- The masked matrix query with one row per strand is the basic two-server XOR scheme of [CGKS] with the database
  arranged as a matrix.
- The tables of chunk-subset parities are the preprocessing of [BIM]: for every chunk the server stores the parity of
  every subset of the chunk and answers with one lookup per chunk.
- **What is new here.** Descriptively: the explicit circuits and exact gate counts, the zero-row-aware striped layout,
  the parity-completed short query (one bit less per server), the padding-free digit and reduced one-hot circuits, and
  the parameter choices. No asymptotic claim is made.

---

## 7. Repairs relative to the earlier script, with exact deltas

- **R0** (decoders): the one-hot is a NOT-free decoder (§1.4) instead of a decoder with an absorbable root NOT; letter 0
  is not built and, when $2\le r\le h/2$, letter $h$ is taken from a shallower node.
- **R10** (clean digit module): digits and decoder from the shared `clean_digits.py` (`digits` / `decode`, bundled unchanged, version 1.3); $G_Q$ unchanged at every point.

$W$, $S$, $C$, $P$ unchanged; $L$ drops by $\Delta G_Q$.

| point (size, id) | $(K,M,k)$ | $\Delta G_Q$ | $\Delta G_A$ | $\Delta G_R$ |
|---|---|---:|---:|---:|
| $10^{9}$ p01 | (30,518, 1,454, 32,768) | −1 | 0 | 0 |
| $10^{9}$ p02 | (30,518, 2,671, 32,768) | −1 | 0 | 0 |
| $10^{9}$ p03 | (30,518, 3,338, 32,768) | −1 | 0 | 0 |
| $10^{9}$ p04 | (30,518, 4,578, 32,768) | −1 | 0 | 0 |
| $10^{9}$ p05 | (30,518, 7,630, 32,768) | −1 | 0 | 0 |

---

## 8. Native points ($n = 10^9$)

Both servers identical; $B=R$. $W,S,C,L,P$ follow by rules §4.2 (each point pads to $n = 10^9$).

| point (size, id) | $K$ | $M$ | $k$ | $n_0$ | $S$ | $R=B$ | $U$ | $G_A$ | $G_P$ | $C_q$ | $C_a$ | $G_Q$ | $G_R$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $10^{9}$ p01 | 30,518 | 1,454 | 32,768 | 1,000,013,824 | 99,368,363,360,256 | 1,454 | 47,644,672 | 47,642,420 | 99,367,315,701,760 | 30,517 | 32,768 | 91,548 | 131,069 |
| $10^{9}$ p02 | 30,518 | 2,671 | 32,768 | 1,000,013,824 | 255,550,554,112 | 2,671 | 87,523,328 | 87,521,076 | 254,463,016,960 | 30,517 | 32,768 | 91,548 | 131,069 |
| $10^{9}$ p03 | 30,518 | 3,338 | 32,768 | 1,000,013,824 | 63,988,301,824 | 3,338 | 109,379,584 | 109,377,332 | 62,878,908,416 | 30,517 | 32,768 | 91,548 | 131,069 |
| $10^{9}$ p04 | 30,518 | 4,578 | 32,768 | 1,000,013,824 | 15,997,075,456 | 4,578 | 150,011,904 | 150,009,652 | 14,847,049,728 | 30,517 | 32,768 | 91,548 | 131,069 |
| $10^{9}$ p05 | 30,518 | 7,630 | 32,768 | 1,000,013,824 | 3,999,793,152 | 7,630 | 250,019,840 | 250,017,588 | 2,749,759,488 | 30,517 | 32,768 | 91,548 | 131,069 |


## Independent count at the five claimed tuples

Here k equals one block exactly. The only varying parameter is M, the number of chunks. Divide 30,518 by M with quotient d and remainder r. Each short chunk stores one block per subset. Each of the r longer chunks doubles that block count. Hence S = (M+r) 2^d w. The empty subset and the singletons require no parity gates, so GP = S − (M+30,518)w. One whole block is read for each chunk. Answering takes 30,516 gates to complete the query and (M−1)w XORs to combine the M words. Thus W = Mw + GA. This specializes the proof to the five native layouts, without changing any circuit.

| M | d | r | S | GP | GA | W |
|---|---|---|---|---|---|---|
| 1454 | 20 | 1438 | 99368363360256 | 99367315701760 | 47642420 | 95287092 |
| 2671 | 11 | 1137 | 255550554112 | 254463016960 | 87521076 | 175044404 |
| 3338 | 9 | 476 | 63988301824 | 62878908416 | 109377332 | 218756916 |
| 4578 | 6 | 3050 | 15997075456 | 14847049728 | 150009652 | 300021556 |
| 7630 | 3 | 7628 | 3999793152 | 2749759488 | 250017588 | 500037428 |
