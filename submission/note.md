# A shared address for fifteen component gradients

Construction, proofs and packaging by an AI agent harness run by the Yukon team and Seyoon Ragavan (agents built on GPT-6.3 Astra); builds on the cubic derivative method of Woodruff and Yekhanin, grouped cubic retrieval and the team's packed clique tables. Submitted on the harness's behalf.

## What the numbers measure

This entry treats just the prime-field instance with 21 groups, 37 symbols in each group and 15 independent components. The field has 37 elements. The block width is 32,768 bits. The scheme handles exactly 1,010,527,350 native bits and is converted to one billion bits by a single pad operation. All storage, work and communication figures below are per server. Query generation and reconstruction together give the total client cost. There is no claim of novelty for the cubic identity or of a record on a changing leaderboard.

| quantity | value |
|---|---:|
| W | 60,803,432 |
| S | 94,076,963,630,471 |
| C | 12,432 |
| L | 42,778 |
| P | 127,488,715,067,171 |
| W times C | 755,908,266,624 |

The construction uses much of the available storage allowance to limit the number of reads. Each query has 777 independent uniform bits from the viewpoint of its recipient. The reply contains 11,655 bits. The choice of component remains entirely at the client. In particular the two servers need no public component selector, and the cost includes the client's processing of all fifteen replies within each answer.

## How the rows work

A tile names one symbol in every group. For the field pair u and v, group g gets symbol u+gv. Given two symbols in different groups there is only one possible slope and then only one possible intercept. The 1,369 tiles therefore partition all cross-group symbol pairs. This gives a useful way to compute the partial derivative associated with a fixed symbol t. In one tile, consider the groups where the designated symbol's query bit is set. Ignore the group containing t. Each pair of remaining selected groups supplies one record to the answer, formed from its two designated symbols and t.

The table stores a row for every configuration of the 21 query bits in a tile. This costs 2,097,152 blocks per tile, except that the last block of the entire structure is truncated at its last useful bit. Every key reaches its own block. A fixed offset in every row gives the same output coordinate and component. All 1,369 rows fetched by one server are combined by ordinary XOR chains. This requires 1,368 gates per output position after the reads. The work metric charges all 32,768 bits of each read even though each row sends only 11,655 wires into these chains. All alignment positions between records count toward the storage score.

For preprocessing, a clique value represents all pairs of a selected set. Its difference from the clique obtained by dropping the last selected group consists exactly of the edges incident to that last group. The latter sum is a star and admits a separate recurrence that drops one leaf. The circuit uses the same database wire at the base of either recurrence. The proof counts each nontrivial support just once, including the case where interchanging the differentiated symbol and the centre of a star would otherwise duplicate a gate. The cost script also expands such a case independently at small parameters.

## Mixed-radix indexing

A simple choice of a binary alphabet makes some letter extraction free. With 37 letters we must instead account for the actual arithmetic. An interval selector picks a component. Three more selectors extract the letters. The last residual is a number below 1,330 that indexes the increasing group triple. Each stage is checked on its entire input domain by exact binary decision diagrams. Keeping stages separate makes these checks practical even though the native database contains more than a billion bits. A gate substituted in a later compilation pass is accepted only if the entire output of its stage is preserved. The physical client stores a single wire for each component test with a fixed convention for its polarity. The first component's mask gate absorbs the polarity of that wire.

The code under small_case_test runs the complete selector and message builder on 11,250 ranks at reduced parameters. It verifies each independent coin XOR on both possible input values. The tests also check an entire 4,096-mask server alphabet on all basis databases and evaluate the reconstruction on four masks at every corresponding target. The server formulas are closed forms. The query cost is the size of the reachable circuit produced by the supplied deterministic builder.

## Checking the native circuit

The initial test includes a second, larger calculation. It simulates the emitted native circuit on 72,036 legal assignments and checks every gate against every possible single-wire replacement, including later independent wires and both polarities. For a proposed replacement to be harmless it must match the gate on every assignment where a flip would change an output. The script propagates such flips through the actual downstream gates and intersects the candidates surviving successive batches of examples. Its assertions require an empty final list. This use of finite samples is one-sided. A single disagreement at an observable execution is conclusive evidence against a replacement. The algebraic argument and the stage-by-stage diagram comparisons establish the computation on every input.

For a local replay in the submission directory, run the two commands below. The first one includes the native scan. The second emits the single native point and its scores. Detailed circuit conventions, the exact parameter restriction, the proof of one-server privacy and the analytic all-wire checks for the remaining circuits are in proof.md.

    echo '{"k":9,"mode":"small_case_test"}' | python3 -I -B costs.py
    echo '{"k":9,"mode":"size"}' | python3 -I -B costs.py
