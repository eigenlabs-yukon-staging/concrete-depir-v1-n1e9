# Conic letters for a three-position majority decoder

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval, and the majority base of DepirCheaper Complexity v2 submissions 165 and 186. Submitted on the harness's behalf.

## What this entry measures

This entry concerns a database of 10^9 bits. There is one point, at native size, so no replication is needed.

Both servers keep exactly the input bits. No auxiliary table, block-alignment padding or redundant copy enters preprocessing. A query makes one pass over those bits at each server. All displayed work figures include the charge for every block read, even the partially filled block at the end. The five entries in each row are the exact costs of the native protocol at the listed size. We make no claim to a live record. Communication is the per-server sum of its received and sent bits. Reconstruction and query generation together determine the client count.

| k | W | S | C | L | P |
|---|---|---|---|---|---|
| 9 | 5003683838 | 1000000000 | 4607 | 12542 | 1000000000 |

## A small majority calculation that survives at finite sizes

Take a record with three designated coordinates. At a server, the term contributed to the reply at one of its coordinates is the data bit times the product of the query bits at the other two. These three products are the three quadratic terms of majority on three bits over the binary field. Keeping their results in separate coordinate sums gives a convenient two-server decoder.

The client chooses three target coordinates and arranges for the two query vectors to differ exactly there. The client combines only those three reply positions from each server. For the target record, switching all three input bits complements majority, so the two local contributions differ by exactly the data bit. For any other record the intersection with the target has size zero, one or two. Size zero contributes nothing. At size one the selected coordinate uses only unchanged partners. At size two each changed factor contributes the same unchanged partner, and the two copies cancel. Thus the decoder is exact on every choice of coins. The proof file also gives the identity in polynomial form.

This uses only the local majority primitive of the longer constructions. In particular the displayed costs do not come from substituting a finite database size into an asymptotic bound. They come from a specific assignment of supports and a circuit that computes the answer at those parameters.

## Separating group choice from letter choice

Think of the index as a high part choosing three groups and a low part containing three equal-width words. One ordinary implementation would send the first word to the first selected group, the second word to the next group and the third to the last. A group could then need different words depending on its position in the selection.

Here each group always uses the same linear function of the three words. The functions are obtained from the evaluations of a quadratic polynomial in a binary field, with two extra coefficient positions. One is the leading coefficient, the other the middle coefficient. Every triple of these functions is invertible. For example, once the middle coefficient is given, two finite evaluations at distinct arguments give two equations in the constant and leading coefficients, with unequal squared arguments. This is where characteristic two is useful.

As a result the high part of the address needs to report just membership in a group triple. Its gate list is explicit and can be exhaustively checked at the real rank count. The low part generates a letter in every group independently of those membership flags. Binary prefixes used by several linear functions are shared. Inside each group, split the letter into two bit strings. Decode each half, gate one half with the membership bit and form the rectangular product of the halves. This is the indicator of the selected coordinate, with zero in every inactive group.

The support has odd weight, which lets the client omit one random coordinate. A server fills in the missing bit by parity, using different conventions on the two sides. Each transmitted query is uniform for every target. All parity gates are included in the cost.

## Reusing pairs at the server

Every group triple has a pair of the same colour when there are two colours. Choose that pair deterministically, choosing the first pair in a fixed order if all three match. Group records by their chosen pair of actual coordinates. The two coordinates of the pair need the same intermediate sum of data bits times third-coordinate query bits. The third-coordinate output uses a product of the pair's query bits, also shared by all records in the group. No intermediate persists between requests.

A complete triple of groups visits every possible pair of letters. Put the incomplete final triple on a pair already covered by a complete triple. This keeps the count of distinct products exact even when the database size is not a multiple of the full three-word domain. The proof derives all costs from the resulting pair count and the client gate lists.

## Verification

Use the size and small_case_test inputs in submission.json on standard input with python3 -I -B costs.py. The size mode enumerates the declared points. The other mode checks every actual group-selection rank, exercises the field and decoder subcircuits, and verifies a 201-record instance on all 32,768 masks. It tests basis databases as well as a fixed combined database. The proof describes the linearity argument that extends those tests to all data.

For real sizes the proof gives output-level arguments for substitution by constants or any existing non-descendant wire, including negations. The rank selector additionally receives an exhaustive check against all its non-descendant wires and complements. For the small circuits, python3 -I -B sample_scan.py tests all such replacements on sampled joint executions across all indices. It reports zero unresolved candidates. This sampled check concerns the small circuits only. No full alternative-wire scan of the complete real-size instance is claimed. The checker inputs carry an exact pad conversion at the headline size.
