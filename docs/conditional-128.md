# What would establish a 128-bit work factor?

**LatticePost has a conditional work theorem. The required hardness bounds are open.** Here “128-bit work” means that a forger reserving at most $2^{128}$ units under the prices below has probability **strictly below one half** of forging a packet at a new pair of frame and reconstructed commitment. This concerns one key, all 33 profiles, coherent reads of ideal streams and adaptive classical signing attempts, including rejections. A fatal failure ends the experiment without a win.

For every new valid packet, including a different signature at an issued pair, use the [strong comparison and its separate thresholds](strong-comparison.md). The bounds here apply to new pairs alone.

Two reductions reach that conclusion. The second can also be expressed using the ordinary rounded key and a separate comparison test. Each row below is sufficient on its own. Each bound must hold through the reduction ceiling $B$, including the reader's memory and oracle access.

| Route | Sufficient computational premise | Lean theorem |
| --- | --- | --- |
| Direct lattice games | Full Module-LWE distinguishing advantage at most $7/32$ **and** seed-based SelfTargetMSIS success at most $7/32$ | [DirectWork.work128](../proofs/Direct128.lean) |
| Structured key | Key-only success at the ordinary verification equation at most $7/16$ when the challenger also supplies the genuine low column | [FullColumn.work128](../proofs/Conditional128.lean) |
| Structured key via rounded input | Ordinary key-only success at most $1/16$ with the public key alone **and** advantage at most $3/16$ for the one-run Module-LWE test | [RoundedBridge.work128](../proofs/Rounded128.lean) |

All three rows use an ideal digest collision estimate and require an implementation within the prices. The direct route retains the two [original problems](quantum-hardness.md). The second row avoids both explicit lattice assumptions by granting the reader additional information. The third row removes that grant from the ordinary verification game. A bound on ordinary forgery alone would leave the decision term open.

The [requirements for an unconditional lower bound](unconditional-hardness.md) specify a separate question about frames never attempted. They spell out how to replace the hardness hypotheses with a proof for every algorithm in a defined machine model. They also distinguish a common work reservation from a limit on each path's total cost.

[The stronger comparison](assumption-coverage.md) also checks a common bound on cost divided by success or decision advantage across three games. That premise is optional and concerns a family of costs. The fixed thresholds on this page do not imply it.

## What the reductions prove

Write $P$ for success at a new verification point, $D$ for the decision advantage, $S$ for seed-target success and $F$ for success at the ordinary verification equation with the unrounded column supplied. Let $r$ be the cap on outside raw reads and $T$ the cap on signing attempts. For $3r+1\le2^{125}$ and $T\le2^{104}$, put

$$
L(r)=2^{-918}+4(2r)^2(2^{-256}+2^{-512}).
$$

The two bounds before estimating collisions are

$$
P\le D+S+C_{\rm uniform}+L(r),\qquad
P\le F+C_{\rm structured}+L(r).
$$

The first follows from [QuantumTarget.raw](../proofs/WireTarget.lean). The second is [FullColumn.raw](../proofs/FullColumnGame.lean). Neither requires a hardness bound for this step. The two collision clients sample different column distributions. Treat their probabilities separately. The terms within each inequality refer to the precise constructed clients. One can upper-bound them by security guarantees over wider classes of algorithms.

### Why the second inequality has only one computational term

1. Remove the hidden setup entries and apply the existing signing simulation on the structured column $t=As_1+s_2$. The losses are already in $L$. The public key and digest use the high part $t_1$ throughout.
2. Give the resulting reader the expanded matrix and **the actual $t$**. With it the reader can simulate each attempted signature privately, retaining the latest override at each successful challenge input. It has no signing oracle and never receives either short secret vector. Its original challenge oracle remains read-only.
3. If the digest and reconstructed commitment together miss the index, no private override changes the answer there. Submit the frame and the same signature to the ordinary verification equation. The original 48-byte seed has to match. The reader can discard submissions that fail the frame box test.
4. A winning new point matching a successful challenge input supplies two distinct frames with the same digest. Charge this outcome to the structured collision client. [The split](../proofs/QuantumLift.lean) holds at each fixed column before averaging. There is no assumption about the conditional distribution of the low bits.

[FullColumnKeys](../proofs/FullColumnKeys.lean) proves exactly which side information suffices. Coefficient by coefficient, $t=8192t_1+t_0$ with $-4095\le t_0\le4096$. Supplying $(t_1,t_0)$ gives the same initial state and client as supplying $t$. The ordinary verifier still uses $t_1$. The standard [FIPS 204 key and verification algorithms](https://doi.org/10.6028/NIST.FIPS.204) omit $t_0$ from the public key. For the compiled reader, the [rounded-key proof](rounded-bridge.md) gives $|F-O|=2D_1$, where $O$ uses a fresh compatible column and $D_1$ is the advantage of a particular one-run test. This yields the third row. The structured collision term is unchanged. A [four-run alternative](rounded-bridge.md#why-four-runs-work) uses a different decision test through $4B$.

### How digest collisions enter

For each route separately, take independent uniform 512-bit digest prefixes, consistent on repeated queries, with the public key hash and all other independent streams sampled separately. The two distinct frame encodings have distinct digest inputs by [the wire layout](wire-proof.md). Outside mixed reads can compute and uncompute their selected digest answer in two accesses. Charge one digest per signing attempt and one at final submission. This gives at most $s=2r+T+1$ sequential digest queries, including comparisons with the stored history.

For this circuit realization, [Chung et al., Theorem 5.29](https://arxiv.org/pdf/2010.11658#page=21) gives the conservative bound $C\le4096(s+1)^3/2^{512}$ by adding a dummy second lane. The [derivation](quantum-comparison.md#4-from-simulated-signatures-to-an-ordinary-forgery) requires independence from the digest table outside those accesses. The argument permits the column and the other tables to be fixed first. It applies under both column distributions. In particular, unpriced advice about the digest table would invalidate the estimate.

[FullColumnLoss](../proofs/FullColumnLoss.lean) proves the arithmetic with common denominator $2^{918}$. The digest theorem and compilation to its oracle interface are external. Lean leaves the corresponding digest estimate explicit in each route, since arbitrary auxiliary functions in the mathematical game can include a constant digest.

## Work and memory

Use the [indexed example prices](resource-bounds.md). Reserve $W$ for the forger's own work, including state preparation, classical control and measurements. The following **total reservation** is an assumption about the workload, including service calls. A separate cap on each term would allow more work.

$$
W+2^{22}r+2^{26}T\le2^{128}.
$$

Consequently $r\le2^{106}$ and $T\le2^{102}$. At these caps Lean proves $L+C\le2^{-39}$ for the applicable digest estimate. This implies $P\le7/16+2^{-39}<1/2$ under any row of the table. A $50\%$ forger would therefore yield $F\ge1/2-2^{-39}$ or, for the direct route, $D+S\ge1/2-2^{-39}$.

Charge a coherent 128-bit indexed lookup one unit, as in the sensitivity calculation. The indexed history adds 1,672 reads and 2,304 logic gates per outside call. For the two reader types, the charges **in addition** to the total reservation are

| Client | Setup and final check | Per outside read | Per attempted signature |
| --- | ---: | ---: | ---: |
| Decision | $2^{26}+2^{26}$ | 3,976 | $2^{20}+1024$ |
| Target or ordinary full-column reader | $2^{26}+2^{27}$ | 3,976 | $2^{20}+32$ |

The full-column reader uses the target allocation because it checks the same index of successful challenge inputs and can omit forming the lattice offer. The rounded-key reader and the one-run comparison use this row with an additional fixed $2^{24}$ units for public expansion, sampling, packing and control. Each execution fits separately under

$$
B=2^{128}+2^{122}+2^{113}<1.0157\cdot2^{128}.
$$

The $2^{122}$ term comes from charging at most $1/64$ of the reserved read and trial costs for lookup and insertion. The remaining $2^{113}$ covers startup, the final check and history traversal. Each client is priced separately. The increase in this common ceiling is less than **1.57% of the full reservation**. Individual workloads can have a larger relative overhead.

[FullColumnWork](../proofs/FullColumnWork.lean), [RoundedWork](../proofs/RoundedWork.lean) and [DirectPlayers](../proofs/DirectPlayers.lean) check the path charges, exact sums and ceiling. Indexed history reservation is below $2^{127}$ bits per client, excluding base registers, other working memory, lookup scratch and oracle infrastructure. Even that upper budget is enormous. The prices have no calibration in physical instructions. Replacing the indexed memory by a scan, making raw reads longer or granting the attacker cheaper calls requires repricing.

**Sensitivity to the attacker model.** [FullColumn.cheaperReads](../proofs/Conditional128.lean) charges the forger just 32 units per raw call with $W+32r\le2^{128}$ and allows up to $2^{104}$ attempts separately. The reader keeps the original prices. Its upper budget becomes $2^{146}$ and the loss at most $1/32$. Even here $7/16+1/32<1/2$, provided the full-column premise holds through that larger budget. This is why an unqualified operation count would be misleading.

## What the Lean hypotheses mean

The reader type supplies an initial state and a read-only client tree indexed by public inputs and independent background data. The scores in [FullColumnGame](../proofs/FullColumnGame.lean) and [DirectPlayers](../proofs/DirectPlayers.lean) can be evaluated without a signing service. The explicit realization predicates connect those abstract players to a chosen machine model. They must charge all computation, enforce the allowed oracle interfaces and memory, and cover the particular compiled clients at the indicated budgets. An unconstrained mathematical table index is not evidence of efficient access. A hardware, circuit or time claim needs a separately justified realization.

The [structured witness theorem](../proofs/Conditional128.lean) and [direct witness theorem](../proofs/Direct128.lean) expose the reductions even without the final hardness premises. Neither theorem establishes a general lower bound on computation after loading the input. The [input-access results](input-queries.md) do not imply any row of the table.

The [Jackson–Miller–Wang theorem](https://eprint.iacr.org/2023/1968) does not close the direct route at these parameters. Its radius condition already fails at auxiliary noise one, as checked in [DirectBudget](../proofs/DirectBudget.lean). The full seed and expansion interface also differs. NIST's Category 3 claim for ML-DSA-65 in [FIPS 204 §4](https://doi.org/10.6028/NIST.FIPS.204) provides neither a score bound for these games nor a calibration of this cost model.

## A separate probability goal

At $r\le2^{59}$ and $T\le2^{104}$, setup, simulation and the indicated digest estimate together cost at most $2^{-133}$. [FullColumn.probability128](../proofs/Conditional128.lean) proves $P\le2^{-128}$ if the full-column reader has $F\le31\cdot2^{-133}$ at its actual cost. [RoundedBridge.probability128](../proofs/RoundedEndpoint.lean) permits $O+2D_1\le31\cdot2^{-133}$ in place of the premise on $F$. The [direct alternative](quantum-hardness.md#two-conditional-budgets) has its own premises. The constant-success work theorem does not imply either small-probability premise.

These statements cover ideal streams and exact private sampling. Any approximation for bounded sampling, pseudorandomness, concrete SHAKE or implementation leakage needs its own justification and margin. The [production decision](production.md) remains experimental.

## Reproduction

Run `sh proofs/check.sh --wire` and `python3 tests/conditional128.py` from the repository root. The [independent checks](../tests/conditional128.py) cover rounding cells, a small structured game, exact loss, extreme workload allocations and sensitivity to the memory price.
