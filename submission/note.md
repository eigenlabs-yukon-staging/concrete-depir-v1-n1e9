# Packed cubic components at one orthogonal-array clique address (n = 10^9)

> Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra and Claude Opus 5.5); builds on Woodruff–Yekhanin, CCC 2005 (“A geometric approach to information-theoretic private information retrieval”) and, as motivation, the public Complexity v2 submissions #133–#138 (iterated exchanges, aligned ladders and seam matching, with their short-message companions), #141 (indexed punctured Boolean layer) and #149 (density-77 indexed Boolean layer). Submitted on the harness's behalf.

## What this submission is

A two-server, perfectly correct and perfectly private PIR scheme with exact concrete costs. Its base is the
degree-3 partial-derivative protocol of Woodruff and Yekhanin. The client sends a uniformly random m-bit vector Y
to one server and Y ⊕ E to the other, where E marks the three symbols of the target label. Each server returns
the first partial derivatives of a cubic polynomial at its query. The client combines the two answers on the three
marked coordinates and gets the target bit (cross terms cancel in pairs). Each server sees a uniform vector
whatever the index.

The layout follows an idea motivated by the public Complexity v2 submissions #133–#138 (iterated exchanges, aligned ladders and seam matching, with their short-message companions), #141 (indexed punctured Boolean layer) and #149 (density-77 indexed Boolean layer): share symbol names globally across local records and
cancel repeated terms by parity. The construction here is derived from that idea, not a literal instance of those
schedules.

Three choices make the concrete costs small at this size.

1. **Orthogonal-array tiles.** The m = h·b symbols form h groups of b letters. The server keeps T = b² tiles from a
   strength-two orthogonal array over a field (or a product of a binary field and a prime field). Every pair of
   symbols from different groups lies in exactly one tile. A tile's h query bits form a key, and one read per tile
   returns a precomputed row. XOR-ing the rows of all tiles yields exactly the m partial derivatives, because each
   pair product appears in exactly one tile. So a query costs T reads, not one read per pair.
2. **Packed components.** Here the record block w = 32,768 bits is much longer than m. Every label therefore holds
   d independent data bits ("components"), all served by the same query and the same read. Each block stores the
   d rows of a key side by side. The answer is d·m bits; the client decodes all d components and keeps the one
   selected by the index. The table count does not grow with d, so n grows by a factor d at no extra reads.
3. **An exact client circuit.** The client's index-to-query circuit is compiled from interval thresholds,
   constant selection and borrow chains, with a decision-diagram compiler that merges equal gates on the valid
   index domain. The query is then assembled from prefix trees on the offset digits. Every gate is counted in the
   standard two-input model; G_Q and G_R are built gate by gate by the cost script.

The server preprocessing builds every stored row incrementally: a row bit for a selection of groups is the row
bit of the selection without its highest group XOR a "star" from that group, and stars grow one leaf at a time.
Values that coincide exactly (a star seen from either of its two common symbols) are built once. The preprocessing
gate count is the closed form G_P = d·T·(2mH − Σ*) proved in the proof.

## The emitted point at this size

| point | (h, b, d, low bits) | conversion | W | C | L |
|---|---|---|---:|---:|---:|
| p0 | (21, 32, 23, 2) | pad | 49,365,920 | 16,128 | 49,709 |

All five scores (W, S, C, L, P) are in `submission.json`, checked by the track's point checker. At n = 10^9 the point is submitted for the W×C and W×L objectives.

**Documented repair.** The client query circuit of p0 had four removable gates under the all-wire padding rule (three replaceable by existing wires of its index circuit, one left dead). They are removed: G_Q = 3,319 instead of 3,323, so L = 49,709. W, S, C and P are unchanged (proof section 4.5).

The client stores the underlying physical component wires. The component-zero wire is the complement
of its selection flag. Its only consumer uses AND with a negated second input, still one binary gate.
The executable checks that truth table and the positive signs on all remaining flags. Section 4
explains why the query certificate and reconstruction results are unchanged. The structured claim
covers only this native tuple, including its specified finite field.

## What is certified about padding

The padding rule (rules section 5, item 3) asks that no gate can be replaced by a constant, an existing wire or a
negation without changing an output on some valid execution. This submission certifies the following at the
emitted size; the proof (section 8) gives the method for each circuit:

- **Client query circuit (3,319 gates): full mode, output-level, exact; checkable here (`certify`).** No gate can
  be replaced by 0, 1, one of its inputs, any other existing wire of the query circuit, or a negation of these,
  without changing an output (second query or component flags) on some valid execution. Every candidate of every
  gate is refuted by an execution listed in `certificates/query-p0.txt` (5,056 valid indices). The repaired circuit
  equals the construction on all 1,002,373,120 valid indices (decision diagrams).
- **Reconstruction circuit (46,390 gates): full mode, output-level, by proof (Lemma R+).**
- **Server preprocessing and answer folds (G_P = 33,135,472,957,440 and G_A = 15,811,488 per server; not built at
  this size): full mode, output-level, by proof (Lemma S+).**

"Output-level" means the comparison is made at the circuit outputs over valid executions. Everything above is
checkable inside the submission. `certify` re-runs the query-circuit certificate: an exact equivalence of the
repaired circuit with the construction on every valid index, plus refutation of every candidate replacement of
every gate by executions listed in `certificates/`. The reconstruction and the server circuits are covered by
written proofs for arbitrary existing wires, including the restrictions imposed by honest answers and
the observation domains of masked gates (Lemmas R+ and S+).

One parameter class is excluded by the theorem's conditions and documented in the proof: when the number of
high tests per role is 2, two guarded tests of a group are complementary wherever observable (padding). The
emitted point is far from that class (8 or more high tests per role).

## How to check it

```
echo '{"mode": "size", "k": 9}' | python3 -I -B costs.py
echo '{"mode": "small_case_test", "k": 9}' | python3 -I -B costs.py
echo '{"mode": "certify", "k": 9}' | python3 -I -B costs.py
```

`size` rebuilds the client query and reconstruction circuits at the emitted point. It prints the eight
per-server quantities, the two client gate counts and the five converted scores. `certify` checks the emitted
query circuit as described above. `small_case_test` (about 29 s) runs:

- field certificates for every polynomial and primality of the odd factors;
- the index circuit on every valid index of three reduced instances, including one with a documented repair;
- the server preprocessing at five small shapes (prime, binary and product arrays), with built gate count equal to
  the closed form and every stored row equal to its definition for every basis database;
- the whole protocol at two small shapes on every index, every query mask and every basis database (hence every
  database, by linearity). These use the built server tables, the reads at both keys, the built answer folds and
  the built reconstruction circuit;
- strength two of the arrays of every factor used by the emitted point.

It finishes with a branch-coverage table. Every construction branch used by the emitted point also fires in the
exhaustive tests.

## Scope and honesty notes

- The theorem applies only to the single displayed tuple. Only the listed native point is emitted at this size; the track checker
  performs the conversion.
- S, B, R, U, G_A and G_P are closed forms. They are proved in the proof and checked against built circuits at
  small parameters on the same code path. G_Q and G_R are procedure-defined and built at the emitted point.
- Cost changes relative to the construction as first written are documented repairs of the client query circuit
  only. They lower L and leave W, S, C and P unchanged.
- Correctness and privacy are perfect (no error, no leakage). There are no hints and no server coins.
