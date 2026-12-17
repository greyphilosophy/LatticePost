# What do the two reductions cost?

The [direct quantum proof](quantum-hardness.md) converts one forger at a new verification point into two alternative clients. Neither asks for signatures or rewinds the forger. The computation that each client adds can be large. **The two largest costs are answering coherent reads through a mutable private history and simulating every signing attempt, including failures.**

The [input-access bounds](input-queries.md) give concrete lower bounds for the two lattice tasks in a coefficient-query model and a two-wire circuit model. The read bounds are below the cost of reading an entire column. The budgets below go in the other direction. They tell us **how much work a hardness assumption must cover**, given prices for the operations in the proof. They supply no estimate of the optimal cost of solving either problem.

The [conditional work theorem](conditional-128.md) also considers a shared reservation for local work, outside reads and trials. That workload differs from the independent maxima below. It gives the exact hardness thresholds for each of two alternative security arguments.

## What must be assumed?

Let $W$ cover all of the forger's own work on the longest path, including state preparation, local gates, measurements, classical control and output computation. Let $r$ count outside raw stream calls, and $T$ count signing attempts, on every path. Let $B_D$ and $B_P$ include $W$ and the work charged below for the decision and target clients respectively.

- For $r\le2^{123}$ and $T\le2^{104}$, suppose the digest collision term is at most $1/32$. If the forger wins with probability at least $1/2$, then **one** client attains at least $7/32$ at its own budget. To rule this out, bound decision advantage strictly below $7/32$ through $B_D$ **and** seed-target success strictly below $7/32$ through $B_P$.
- For $r\le2^{59}$ and the same trial cap, to bound forgery probability by $2^{-128}$, it suffices that $D(B_D)\le2^{-130}$, $P(B_P)\le2^{-129}$ and $C\le2^{-131}$. This statement concerns success at a specified workload. It is stronger than a constant-success work target when the workloads coincide.

Here a bound on the two particular clients suffices. Worst-case envelopes over algorithms with the same oracle access, memory and work allowances also suffice. Include the adversary's memory, any oracle infrastructure and the additional storage described below. The collision premise has [separate accounting](quantum-hardness.md). The game covers one key, all 33 profiles and a new pair of frame and commitment. See the [strong comparison](strong-comparison.md) for the additional client needed to cover all new valid packets. Fatal failures stop without a win.

[ResourcePaths.perPath](../proofs/ResourcePaths.lean) verifies the charges on both actual client trees, branch by branch. The two setup probes ignore the private history. Only the third probe of a mixed read needs a lookup. A trial can add at most one override. Measurements do not consume a trial or a read. [ResourceBudget.transfer](../proofs/ResourceBudget.lean) joins this accounting to the half-success theorem at arbitrary prices. The Lean predicate tracks the schedule. A bound on $W$ and a realization within the chosen prices are external hypotheses. A strategy in the mathematical game may have arbitrary initial states and local operations.

## A reproducible sensitivity calculation

Use one unit for a 128-bit classical word operation, an X, CNOT or Toffoli gate, and initially one coherent read of a 128-bit word. This deliberately prices coherent memory optimistically. Each primitive can have a separate weight in [the Lean rate table](../proofs/ResourceBudget.lean). Ideal, consistent access to the independent auxiliary tables, original hash oracle and exact trial coins is part of this example. No physical implementation of those tables is assumed feasible.

Let $L$ be the private lookup charge and $I$ the insertion surcharge. Set $J=32$ for the index and $J=256$ for the scan. At the example prices the exact **budgets** are

$$
\begin{aligned}
B_D &= W + 2^{26} + r(2^{22}+L) + T(2^{26}+I) + 2^{26} + 1024T,\\
B_P &= W + 2^{26} + r(2^{22}+L) + T(2^{26}+I) + 2^{27} + JT.
\end{aligned}
$$

The initial $2^{26}$ covers setup including the public input. The $2^{22}$ per read reserves the two setup calls, original challenge access, dispatch, response and cleanup outside the private lookup. The $2^{26}$ per trial reserves sampling, digest, expansion, polynomial arithmetic, rejection logic and recording. A raw input or prefix can be arbitrarily long in the abstract game. To use these figures a realization must bound the wrapper at that price for its permitted lengths or reprice it. Charge the forger's own response logic to $W$. These round prices are explicit assumptions for sensitivity analysis. They have no calibration in seconds, CPU instructions or fault-tolerant gates.

The last two charges differ for a reason.

- **Decision.** Keep each issued frame paired with its commitment. A tag and up to 1,440 payload bytes fit in 91 words. The scan already keeps the commitment in its address. With path copying, reserve 48 unused words in each newly allocated leaf for the packed commitment, even on a repeated address. The final test checks exact pair freshness and the latest challenge override as well as verification. Reserve 1,024 word operations per attempt for these scans.
- **Seed target.** Exclude a match on the entire 832-byte challenge input. [IssuedIndex](../proofs/IssuedIndex.lean) proves that the existing index suffices. Its one terminal lookup fits in the fixed charge. Retain the conservative 32 words of work per trial and 512 bits of extra storage per trial in the indexed model. For the scan, reserve 256 word operations per trial for exact comparison of 52 words. The original seed is visible. Replacing the oracle by a random challenge polynomial changes this game.

At $W=2^{128}$ and $T=2^{104}$ both clients lie in the following intervals. The example deliberately combines independent caps. It does not assume that a realistic forger reaches them all.

| Outside raw calls | Private lookup | Work per client | Reserved history bits, decision | Reserved history bits, target |
| --- | --- | ---: | ---: | ---: |
| $2^{59}$ | Reversible scan | $[2^{178},2^{179})$ | $<2^{119}$ | $<2^{117}$ |
| $2^{59}$ | Indexed | $[2^{130},2^{131})$ | $<2^{129}$ | $<2^{129}$ |
| $2^{123}$ | Reversible scan | $[2^{242},2^{243})$ | $<2^{119}$ | $<2^{117}$ |
| $2^{123}$ | Indexed | $[2^{145},2^{146})$ | $<2^{129}$ | $<2^{129}$ |

The indexed reservation exceeds $2^{128}$ bits at this cap. A smaller trial cap matters. At $r=2^{59}$ and $T=512$, the added work **excluding** $W$ falls below $2^{84}$ with a scan and $2^{82}$ with indexed memory. Here 512 is a per-key example, not a per-message limit.

## Two ways to answer the same private lookup

[ResourceViews](../proofs/ResourceViews.lean) proves equality to the latest-write view, undo for the scan, the insertion law for the tree, address injectivity and the pointer-width inequalities. The circuit schedules that follow justify the private prices in the specified abstract machine. The code does not synthesize a gate list or a memory controller.

**Scan.** A key is the 832-byte challenge input and the value is the 48-byte seed. Set $K=6656$ and $V=384$ in bits. Start with the base reply, then visit successful entries from oldest to newest. Load each classical value into clean workspace with at most $V$ X gates. Equality with a public constant uses at most $2K$ bit flips and $2(K-1)$ Toffolis to form and erase a conjunction. A conditional swap uses three gates per bit. Preserve displaced values, perform the address-preserving response, then reverse everything, including loading the constants. At most

$$
2(2K+2(K-1)+3V+V)=56316
$$

gates per record suffice for this lookup. Thus $L=56316T$ and $I=0$. Reserve $7040T$ classical history bits plus the terminal history, and $6655+384T$ clean lookup bits beyond the base reply. The scan can use the classical record bits as gate controls fixed before the query. This assumes no further charge for compiling those controls.

**Indexed.** Assume a coherently readable 256-way tree with classical writes. Append the current key byte to a 120-bit node number. Use node zero for a missing path. Retain the pointers and fetch a presence word and three seed words at the leaf. Swap the seed conditionally, apply the response, undo the swap and uncompute the path. This gives 1,672 coherent word reads including inverses, 2,304 logic gates and 107,008 bits of lookup workspace. Address concatenation uses wiring. If one coherent read costs $a$ units, $L=1672a+2304$.

With path copying, at most $1+833T$ nodes are reserved, including the empty sentinel. Charge $I=2^{20}$ classical operations per insertion, enough for 833 nodes with 256 slots at three operations per slot and 64 additional operations per node. The reserved override capacity is $(1+833T)256\cdot128$ bits. Each node fits its 120-bit index even at the largest trial cap. The reservation excludes allocator bookkeeping, the client's base registers and the separate terminal history. Record lengths and loop counters require a constant number of additional words.

## Limiting internal random draws

The exact ideal model charges fixed prices for trial coins and expansion. The following estimates describe a bounded realization with independent uniform bytes. They are additional approximation errors if used in place of the exact clients.

- [ResourceSampling.prefixAgrees](../proofs/ResourceSampling.lean) proves that once 49 positions have been accepted the list agrees with the full expansion. Allocate eight sign bytes plus 504 indices internally. A failure requires at least 456 indices above 207. The moment bound $1072^{504}2^{860}\le256^{504}18^{456}$ gives failure probability at most $2^{-860}$ for one seed. A union over **all** $2^{384}$ seeds costs at most $2^{-476}$, even for an adaptively selected final seed. Only the local expansion is bounded. The external raw stream remains consistent for arbitrary prefix lengths.
- Only the selected profile's component of the trial bundle is inspected. [StreamBuffers.maskTail](../proofs/StreamBuffers.lean) bounds failure to obtain 1,280 offsets from 1,325 fresh 32-bit words by $2^{-309}$ per trial. A union over $T\le2^{104}$ gives at most $2^{-205}$. The [residue argument](stream-interface.md) couples the accepted offsets to uniform draws.

For a fail-closed bounded client, couple to the ideal client until either failure. One success probability changes by at most $\epsilon=2^{-476}+2^{-205}$. A decision advantage involves two experiments, so reserve $2\epsilon$ for it. Reserve these margins **inside** the desired thresholds before using the exact-client implications. The public signer retains its existing limit. No claim about concrete SHAKE, entropy quality or the cost of generating the auxiliary tables follows.

## Interpreting the remaining gap

As an illustration only, suppose a game had a proved score bound $B/2^k$ through the stated budgets. At $r=2^{123}$ the exact example prices would make $k=245$ for the scan or $k=148$ for the indexed layout sufficient for either game at the constant threshold. At $r=2^{59}$, sufficient values for decision and target respectively would be 309 and 308 for the scan, or 261 and 260 for indexed memory. [Lean checks those multiplications](../proofs/ResourceBudget.lean). **There is no established linear score law for either game here.** These exponents are neither security levels nor attack costs. A nonlinear advantage bound could be used directly instead.

The missing result is a time, circuit or time–memory lower bound that applies to the full-input clients with their independent oracles. In particular, both clients can load the column during startup. The [coefficient-read theorems](input-queries.md) alone cannot justify a production security claim.

## Reproduce

Run the following commands from the repository root. The report accepts ordinary integer counts. Use `--memory` to set the coherent read price, `--raw` to reprice the wrapper and `--trial` to reprice one simulation attempt.

```sh
sh proofs/check.sh --wire
python3 tests/resource_bounds.py
python3 tests/resource_bounds.py --report
python3 tests/resource_bounds.py --report --work 0 --reads 576460752303423488 --attempts 512
```
