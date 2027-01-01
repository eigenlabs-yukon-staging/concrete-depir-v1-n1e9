# Prime-field packing for grouped cubic retrieval

## 1. Exact claim and protocol

The theorem covers only h = 21, b = 37, d = 15 and w = 32,768. Let m = hb = 777, T = b² = 1,369. A symbol is a pair (group, letter) numbered bg+a with 0 ≤ g < h and 0 ≤ a < b. Labels are triples of symbols in distinct groups. Each of d components holds one bit per label. The native size is d binom(h,3)b³ = 1,010,527,350. At 10^9 use the challenge pad conversion once. Number the records from zero by component, then the three base-b letters in increasing group order (first letter most significant), then group triple i < j < k in colex order with rank binom(k,3)+binom(j,2)+i.

For target component c and label A, let E be its m-bit indicator. Send independent uniform m-bit Y to server one and Y XOR E to server two. Retain the unsigned physical E wires and the following unsigned physical component wires in order, using the one-based netlist IDs in costs.py.

    835 863 892 919 947 975 1003 1029 1056 1083 1110 1137 1164 1191 1190

The signed compiler literal −836 denotes the opposite polarity of physical wire 835. Retain wire 835 itself. The logical component-zero flag is its complement. Implement the first consumer of this wire directly by truth table 4 on (component result, physical flag), which is true exactly on (1,0). The other fourteen consumers have table 8, true on (1,1). These are the fifteen existing component-selection gates. No NOT gate occurs at the query output, in state, or in reconstruction. Observing the physical flag has exactly the same change mask as observing its logical complement. No setup hints, shared randomness, server randomness or adaptation. Each server returns, in component then symbol order, the first partial derivatives at its query of the binary multilinear cubic with the component records as coefficients on their label monomials.

In each component XOR corresponding answers, AND each result with its E bit and XOR these m terms in increasing order by a running sum. AND each component result with its selection flag and XOR the d terms in order. For a label {i,j,k}, a record contributes the cyclic sum of E_i(E_j Y_k + E_k Y_j + E_j E_k). Cross terms appear twice and the triple term three times, giving exactly E_i E_j E_k. The result after component selection is the desired bit. Either query alone is uniform for every target, so correctness and one-server privacy are perfect. Query generation and reconstruction share only the stated state. Reconstruction costs GR = d(3m−1)+2d−1 = 34,979 gates.

## 2. Addressing, answers and layout

Use tiles (u,v) in lexicographic order over the field modulo 37. Tile (u,v) designates letter u+gv in group g. Any two different group indices have invertible difference, so each cross-group symbol pair belongs to exactly one tile. In each tile address a table by the h designated query bits, group zero least significant. For each component and output symbol t store the XOR of records on t and two designated symbols in distinct selected groups other than t's group. A group is selected if its key bit is one. XOR across all tiles separately at every position in tile order. The pair property gives every desired derivative term exactly once.

A row has dm = 11,655 useful positions starting at offset zero in a block. Address the block by the unchanged key wires plus fixed base (tile number times 2^h). Every key is reachable. Different tiles have disjoint address ranges. Gaps are zero alignment positions keeping the following record inside its one assigned block, since deleting even one position would straddle the boundary. Use the same fixed read positions for every key and trim the last block after the last useful bit. All used positions feed folds even when the row contains zero. There is no address arithmetic.

    S = (T 2^h − 1)w + dm,  B = R = T,  U = Tdm,
    GA = (T−1)dm,  Cq = m,  Ca = dm.

## 3. Setup circuit

For fixed component, tile and t, call the other h−1 groups active. The clique on selected active groups gives the row entry. An empty set or singleton gives constant zero and a pair gives a database wire. For each larger set XOR the clique omitting the largest group with the star from that group's designated symbol to all other members. To form a star on two or more leaves XOR the star dropping the highest leaf with the raw record for the dropped edge. A one-leaf star is raw. Computing by increasing size and sharing identical supports forms precisely the required parities.

Per t there are H = 2^(h−1)−1−(h−1)−binom(h−1,2) nontrivial cliques and equally many stars before sharing, since each star corresponds to adjoining its top to its leaves. A clique has exactly one symbol common to all its records, t. The remaining symbols fix the selection and tile. A star has exactly two common symbols, t and the centre. Any two leaves fix the tile. The only double count swaps t and centre when both are designated and all leaves lie below both. These descriptions give the same two parents under the highest-leaf recursion. For lesser common group j there are h−1−j greater choices and 2^j−1−j possible leaf sets. Thus

    GP = dT (2mH − sum_{j=0}^{h−1} (h−1−j)(2^j−1−j)).

## 4. Procedure defining GQ

The signed compiler in costs.py defines the circuit. The native rank uses 30 binary inputs, low bit first. Repeat the following division stage with radices d,b,b,b, starting from count n equal to the native size.

1. Put r = n/radix. Form comparisons at jr for j from 0 to radix inclusive with end comparisons true and false. For a positive internal threshold start with the input bit at its least significant set position. Visit higher positions in increasing order, AND for a set threshold bit and OR otherwise. At each step the result tests the comparison of the processed low bits. AND each comparison with the negation of the next to get digit flags.
2. For each low bit needed for r possible remainders OR the flags whose interval start has that bit set, in adjacent pairs by rounds carrying odd tails. Subtract this number from the input modulo the retained width. For bits a,b and borrow z output (a XOR b) XOR z and propagate ((NOT a) AND b) OR ((NOT (a XOR b)) AND z). Exactly the selected interval start is subtracted, giving the residual in [0,r). Keep the flags, pass the residual to the next stage and replace n by r.
3. Decode the final group rank in a separate stage. For degree p = 3,2,1 form intervals with starts binom(j,p) for j from p−1 through h+p−4. Use the same comparison, interval and residual method with a false comparison at the final exclusive upper bound. Keep flags in each degree and omit the final subtraction. Consecutive starts differ by binom(j,p−1), proving the colex decoding. The code uses identity divisions of radix one before this stage, producing no gates.
4. For each symbol AND its letter and group flags for each possible role, then fold by XOR in role order. Roles are mutually exclusive, giving E. XOR each E with its coin for the second message. Coins directly form the first message.

Each arithmetic stage uses a reduced ordered decision diagram (highest variable first, complemented edges, low child normalized nonnegative, equal children collapsed, identical nodes interned). Mask every stage input bit with validity, mapping invalid inputs to zero. The diagram is a compile-time truth representation. The recursive gate operation takes the highest variable, applies the truth table on the two cofactors and interns the result. Induction on that variable establishes exact equality testing. Intern equal functions up to sign in order of generation, including constants and inputs. Absorb signs by permuting gate tables.

In direct-consumer rounds visit live nonterminal gates in increasing order, skipping those with an unconditionally sensitive consumer. Try constant zero, then the two operands, each positive then negative, keeping the first choice preserving every immediate consumer's diagram. Apply compatible edits in order, excluding already edited gates and consumers as in substitute. The retained gate functions are checked again. Emit reachable gates by output-order depth-first traversal visiting left before right. In each further round listed in fixes use local IDs (inputs first, starting at one) in the stage with the named input count. Redirect each specified gate to its listed wire, recursively copying from outputs and omitting unreachable nodes. After every edit compare every signed stage output diagram against the original on the entire stage domain. The rows naming 11,250 apply only to a test. The emitted circuit pays one gate per two-input table, including all coin XORs. Compilation and equivalence checks are offline. Counting the live gates gives GQ = 7,799.

## 5. Output-level checks

For the native query the finite certificate is scan in costs.py. It enumerates deterministic valid ranks including interval boundaries and bit perturbations, random prefixes and every terminal colex rank. For every sampled coin assignment also take its complement at the same rank. In parallel bit lanes evaluate all gates. For each gate g, flip its value and recompute descendants topologically. Record the lanes where any second-message or component-state output changes. These suffice since E is also observed through the coin XOR. If some other non-descendant wire or constant could replace g, its value would equal g in every such lane. This follows execution by execution since a differing bit is exactly the flip, and the proposed replacement is unaffected. Intersect candidates across batches, including both signs and wire zero as constant. A surviving candidate is an assertion failure. The 72,036 executions leave none on any of the 7,799 gates. This is a finite witness test for each proposed replacement. Correctness on all ranks follows separately from section 4.

**Lemma R+ (all wires of reconstruction, honest executions, emitted parameters).** Fix the component c
of the target and let A range over all target labels. Write E for its indicator. In component c put
D_t = A1_t ⊕ A2_t for the two answer bits' difference and G_t = E_t D_t. Every G and every
coordinate-chain gate is observed at the final output on this entire domain: there is just one path through
XORs and the true component mask. D_t is observed on the subdomain t in A. Distinguishing a candidate
on the stated observation domain suffices even when the candidate is an ancestor, since it is unchanged.
All data wires vanish at database zero, disposing of complements of data wires. Data-independent wires
(and their complements) cannot match a function that varies with the database at a fixed index and coins.
Other components' data are independent.

For nonempty coordinate set Z put H_Z = XOR of G_t for t in Z. This covers singletons G_t and all prefixes.
At Y = 0 on the database with just record (c,A) set, H_Z is the parity of |Z intersect A|. These signatures
are injective, including the empty set: if a bit vector sums to zero on all legal triples, comparison of
triples with two fixed groups shows that every group is constant, comparison with two common groups shows
all groups have the same constant, and three copies force it to zero. Thus every H_Z is nonzero and differs
from every other such wire. Each answer input has a quadratic term in Y on a single record containing
its coordinate, whereas D and H have degree at most one (the same quadratic cancels in D). D_j differs
from every H_Z: take A avoiding j and a record {j,i,k} with just i in A, choosing k outside A. D_j = Y_k
and all G vanish on this database. With c selected, any component-output sum containing c descends from
the H gate being tested, and any such sum excluding c is zero.

For D_t on t in A, a singleton target record gives 1 at Y = 0 and the zero database gives 0.
D_j for j different from t is distinguished by choosing A containing t but avoiding j and using that
same singleton target record. Any non-descendant H_Z omits t. Choose the other two symbols of A in
distinct groups other than t's, with equal Z membership (at least three groups are available). On the
singleton target at Y = 0 the H value is zero. The quadratic distinction from answer inputs still applies.
Finally the component masks and their output XOR prefixes are observed on all executions. A nonempty
set of components yields the target bit exactly when the selected component is in the set, and zero
otherwise. Different sets thus differ, and no earlier data wire can equal such a function: earlier wires
ignore the component choice when the label, database and Y are held fixed. For the full set one can
vary the target component bit independently of any earlier wire's single data component (d ≥ 2).
This exhausts the reconstruction circuit, including its inputs.

**Lemma S+ (all wires of each server circuit).** Preprocessing computes linear forms in the native
database. Every counted support has size at least two, and section 3 merges equal supports globally.
Indeed a clique fixes t by intersection, then two other symbols fix the tile. A star fixes an unordered
pair of common symbols; two distinct leaves determine the tile, leaving just the possible interchange
already counted. Distinct supports are separated by one database basis vector and complements by zero.
Each clique gate drives a stored bit directly. Each star occurs in the stored clique on its centre and
leaves with coefficient one, since the other summand uses only leaf pairs. Thus any replacement changing
a gate changes a stored output. It can even be observed through decoding: choose the query selecting
exactly these groups in this tile, omitting the group of t, and a target containing t in that component.
A shared star cannot then affect its other coordinate's selected row (that would require t's group).
All uses stay within this tile and component. At the selected row the other summand contains no centre
edge of this star, so the change propagates once. Either server's query can be prescribed freely.

For answering, fix any target containing t in component c; the server query q still ranges freely.
Each data wire for (c,t) is a sum over a nonempty tile set J, a singleton read or a chain prefix, of
monomials x_{c,{t,i,j}} q_i q_j for pairs i,j in its tiles outside t's group. These multilinear polynomials
are distinct and nonzero. Each tile contributes a pair, the pair recovers the unique tile and its
monomial recovers c and t. Equivalently one isolates a term by setting one record and just two query bits.
No query-only wire or constant suffices, and zero data exclude complementary data wires. This covers
every useful read position as well as every fold gate; unused alignment outputs are zero. Every fold
change propagates once to its answer bit and thence to decoding for this choice of target. Removing an
entire read cannot preserve the answer vector either: for any one of its useful coordinates the
corresponding answer chain needs that wire, with all its later prefixes descendants, and no remaining
independent wire equal to it. The same distinctions show no duplicate answer positions. Each query
position can affect a derivative on a basis record; query positions are independent fair bits, and every
answer bit is used on targets containing its symbol in its component. Thus none of these arguments
relies on sampling or on assuming a random database.

## 6. Scope, evidence and relation to previous constructions

The cubic derivative identity is the Woodruff–Yekhanin method. This entry builds on the grouped cubic construction and the Yukon team's packed clique tables. The finite improvement uses a prime alphabet, a common address for fifteen component rows and a separately compiled sequence of mixed-radix stages with exact stage-preserving substitutions. The theorem is self-contained. No general claim about all primes or other sizes is made.

Only GQ is procedure-defined. The small query test builds the same circuit on h = 5, b = 5, d = 9 and enumerates all 11,250 valid ranks against an independent enumeration of the labels. It exercises both pruning methods including the explicit substitution loop. Coin inputs occur only in the final separate XORs, checked structurally. Testing both common coin values therefore covers every coin vector coordinatewise. For the server formulas the script expands all setup keys at (4,3,3) and (5,5,3), including star sharing. At (4,3,3) it evaluates all 4,096 masks on all basis databases in parallel against direct derivatives. It checks the reconstruction gates on all targets at four masks. The tiny cases only test the formulas and compiler. The stated theorem concerns the single native point in section 1.
