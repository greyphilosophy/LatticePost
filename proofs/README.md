# What Lean checks

Run `sh proofs/check.sh` from the repository root with Lean 4.22.0 on your path, or use Elan with the pinned [toolchain](lean-toolchain). Only Lean's standard library is needed. The script treats warnings as errors and prints the axiom dependencies of the named results.

These proofs model selected steps in the [research draft](../docs/security-proof.md). A theorem about an intermediate experiment applies to that experiment under its hypotheses. The [arithmetic and packing models](../docs/implementation-44.md) cover selected C operations. Whole-program correspondence for C and JavaScript remains open.

An axiom report lists foundational dependencies. A theorem can use only standard foundations and still require unproved hypotheses. For example, [the work comparison](../docs/assumption-coverage.md#what-the-work-theorem-takes-as-input) takes the implementation and hardness bounds as inputs.

## Honest signing and recovery

| Question | Lean entry points | Scope |
| --- | --- | --- |
| What happens at each buffer operation? | [RefineRelation](RefineRelation.lean), [RefineTheorems](RefineTheorems.lean), [RefineFinish](RefineFinish.lean), [RefinePaired](RefinePaired.lean) | [Intermediate memory and remaining work](../verification/refinement.md) |
| Does a successful call recover and verify? | [VerifiedPrefix44](VerifiedPrefix44.lean), [VerifiedPrefix65](VerifiedPrefix65.lean) | [Expanded keys and same-source verification](../docs/expanded-keys.md) |
| What does the extracted recovery wrapper accept and reveal? | [RecoveryControl](RecoveryControl.lean), [RecoveryPath](RecoveryPath.lean) | [Acceptance, output and paired observations](../verification/recovery.md) |
| Can a write change bits in an adjacent field? | [WriterStep](WriterStep.lean), [WriterContract](WriterContract.lean), [WriterModes](WriterModes.lean) | [Shared bytes and readback](../verification/writer.md) |
| What connects random bytes and the transform arithmetic to a candidate? | [PolyBytes](PolyBytes.lean), [PolyRecovery](PolyRecovery.lean), [PolyAccess](PolyAccess.lean) | [Polynomial computations and access order](../verification/polynomials.md) |
| How do WP cells correspond to C fields and Lean arrays? | [MemorySource](MemorySource.lean), [MemoryObjects](MemoryObjects.lean), [MemoryAreas](MemoryAreas.lean), [MemoryHandles](MemoryHandles.lean) | [Memory and layout](../verification/memory.md) |
| Which bytes can callers observe on return? | [MemoryRecovery](MemoryRecovery.lean), [MemorySigning](MemorySigning.lean), [MemoryReuse](MemoryReuse.lean) | [Assumptions at each call](../verification/memory.md#what-the-caller-can-rely-on-under-those-assumptions) |
| Who owns the signer and its temporary buffers? | [LifeControl](LifeControl.lean), [LifeOwn](LifeOwn.lean), [LifeInstall](LifeInstall.lean), [LifeSession](LifeSession.lean) | [Constructor, cleanup and disposal](../verification/lifetime.md) |
| Which setup and cleanup events agree across calls? | [LifePaired](LifePaired.lean), [LifeWork](LifeWork.lean) | [Conditional control observations](../verification/lifetime.md#what-an-observer-can-see) |
| What does key expansion install? | [KeySetup](KeySetup.lean), [KeyAccess](KeyAccess.lean), [KeyJudge](KeyJudge.lean) | [Packed key inputs and stored arrays](../verification/keys.md#what-setup-installs) |
| When does a retrying call issue a signature or retire the key? | [CallerRelease](CallerRelease.lean), [CallerIssue](CallerIssue.lean), [CallerFailure](CallerFailure.lean), [CallerTrace](CallerTrace.lean) | [Two budgets and provider replies](../verification/keys.md#signing-with-two-budgets) |
| Does finishing produce the exact signature suffix? | [HintModes](HintModes.lean), [HintRecovery](HintRecovery.lean), [HintAccess](HintAccess.lean) | [Hint generation, packing and clearing](../verification/hints.md) |
| What if a signing candidate never gets issued? | [CandidateRecovery](CandidateRecovery.lean), [CandidateGate](CandidateGate.lean), [CandidateTrace](CandidateTrace.lean) | [Pre-verification recovery and refusal](../verification/candidates.md) |
| Are charges and releases tracked across calls? | [SequenceReports](SequenceReports.lean), [PlanStudy](PlanStudy.lean) | [Budget and lifetime assumptions](../docs/signer-accounting.md) |
| What is checked against C? | [ScalarField](ScalarField.lean), [SourceField](SourceField.lean), [SourceSample](SourceSample.lean) | [Source checks and trust boundary](../docs/source-correspondence.md) |
| Can finite buffers run short? | [ExpansionBound](ExpansionBound.lean), [RetainedTables](RetainedTables.lean), [SetupRates](SetupRates.lean) | [Uniform finite sampling](../docs/finite-shortages.md) |
| How often does a fixed payload finish? | [Interval44](Interval44.lean), [Interval65](Interval65.lean) | [Both endpoints on one byte population](../docs/completion.md#what-the-profile-table-certifies) and [why the variance matters](../docs/completion-variance.md) |
| How does setup affect completion? | [FiniteSetup44](FiniteSetup44.lean), [FiniteSetup65](FiniteSetup65.lean), [LargestProfiles](LargestProfiles.lean) | [Averaged lower bounds](../docs/completion.md) and [largest-payload upper bounds](../docs/largest-profiles.md) |

Use `sh proofs/check.sh --wire` for the Lean build plus executable
comparisons. Run the [Python source checks](../docs/source-correspondence.md) separately to compare
the generated Lean definitions with both C configurations.

## Hardness and proof costs

The [findings and source guide](../docs/hardness-findings.md) covers the [Hardness](Hardness) modules. Start with [Claim](Hardness/Claim.lean) for the open proposition `LatticePost.Fixed.Hard`, [ZeroCall](Hardness/ZeroCall.lean) for a proved special case of the wire game and [Transcript](Hardness/Transcript.lean) for the counterexample to an implication from selected evidence.

The normal build checks the [conditional certificate cutoff](Hardness/Tape.lean). Add `--audit` to run the [separate executable search and kernel replay](../tests/proof_cost/README.md). The extra tools are optional for the Lean build.

## ML-DSA-44 scope

[The 44 analysis](../docs/ml-dsa-44.md) distinguishes signing simulation, which uses the full $t=As_1+s_2$, from the [conditional comparison](../docs/comparison-44.md), whose ordinary client receives $A$ and the rounded column. Numerical hardness remains open.

| Where to start | Result |
| --- | --- |
| [Bounded44](Bounded44.lean) · `boundedTranscript` | Exact counts for adaptive classical tests with fresh finite mask tapes and any fixed challenge and expansion tables. Fatal exhaustion, a retry and a signature have separate continuations. The counting expression can be exponentially expensive. |
| [Simulation44](Simulation44.lean) · `signingSimulation` | Classical simulation error below $2^{-2022}$ for up to $2^{128}$ reads and as many trials. The general bound is in `simulation`. |
| [Quantum44](Quantum44.lean) · `Coherent.signingSimulation` | Two-sided error at most $2^{-880}$ with at most $2^{128}$ trials and at most $2^{129}$ combined reads and trials. Reads may be quantum. Signing is classical. |

The last two rows assume a uniform expanded matrix, an independent uniform challenge table, fresh uniform offsets and a total expansion function. Verify inside the test if the final verdict depends on the table. Neither numerical error includes buffer failures.

### How the results fit together

1. [Sign44](Sign44.lean) checks the four-column product, the 39-term displacement bound, the residual identity and stability of the high digits. [Attempt44](Attempt44.lean) transports the response, commitment and rejection through a permutation for each fixed seed. `acceptedRecovery` connects an accepted response to [Codec44](Codec44.lean).
2. [Adaptive44](Adaptive44.lean) gives the selected profile a uniform marginal and proves equality with the fresh-seed experiment, including the oracle write on release. [Fixed44](Fixed44.lean) counts only seeds consistent with the original lookup. `fixedLaw` includes rejected attempts and `fixedScore` lifts equality to adaptive tests.
3. [Mask44](Mask44.lean) connects independent 32-bit words to the uniform offsets and bounds exhaustion. [Challenge44](Challenge44.lean) models the 248 index bytes after the signs. `boundedExpansion` in Bounded44 supplies this partial expansion to the exact transcript theorem.
4. [Counts44](Counts44.lean), [Rank44](Rank44.lean) and [Peak44](Peak44.lean) bound the mean of the largest commitment probability over all 33 widths. The matrix and mask projection arguments use four rows and four columns. The narrowest source has 667 possible offsets per coefficient.
5. [quantum44.sh](quantum44.sh) emits `QuantumGame44.lean` in the temporary build directory. It uses the shared proof bodies from QuantumPotential through QuantumSimulation with the Sign44 types, oracle space, transitions and exponent 2280. Lean elaborates and checks the result before compiling Quantum44. To inspect the generated source, run `(cd proofs && sh quantum44.sh)` from the repository root.
6. [Wire44](Wire44.lean), [Verify44](Verify44.lean) and [Byte44](Byte44.lean) connect a successful finite attempt to the ordinary verifier. [Machine44](Machine44.lean) and [PackedLoops](PackedLoops.lean) prove the verdict in the [arithmetic and packing models](../docs/implementation-44.md). The wire tests include canonical packets for all profiles, malformed inputs, and the verified fixtures.
7. [Binding44](Binding44.lean) and [Verdict44](Verdict44.lean) prove the strong event split. [Game44](Game44.lean) and [Client44](Client44.lean) include the final verification read and implement the simulated view with a private log. [Comparison44](Comparison44.lean) uses the exact uniform lift. [Finite44](Finite44.lean) adds fatal termination and [Cost44](Cost44.lean) checks path budgets. [WordComparison44](WordComparison44.lean) adds finite auxiliary coins. [ByteComparison44](ByteComparison44.lean) handles byte queries and raw submissions. Run `python3 tests/comparison44.py` for independent arithmetic and small examples.
8. [SharedYield44](SharedYield44.lean) and [SharedYield65](SharedYield65.lean) prove first-attempt and capped [completion lower bounds](../docs/completion.md) over expanded setups. [Geometric44](Geometric44.lean) and [Geometric65](Geometric65.lean) preserve the full geometric term. [FiniteCompletion44](FiniteCompletion44.lean) and [FiniteCompletion65](FiniteCompletion65.lean) include finite mask and challenge buffers in both modes. Run `python3 tests/completion.py` for independent calculations.

The earlier [Recall44](Recall44.lean) strong-forgery transfer covers no signing calls or a public filter over ordinary replies. Its signing-history premise is separate from the interval signer's new comparison.

The remaining sections concern ML-DSA-65. Their bounds do not transfer by changing constants.

## Coverage by published assumptions

[The comparison with published games](../docs/assumption-coverage.md) identifies the precise problems and separates numerical hardness from access and cost assumptions. The proofs below also apply to the case where the ordinary reader receives a successfully generated key.

| Lean modules | What they establish |
| --- | --- |
| [BaselineDecision](BaselineDecision.lean) | Compile both Module-LWE experiments to bit outputs with only private draws, gates and measurements. Preserve each advantage exactly. |
| [BaselineInputs](BaselineInputs.lean), [BaselineRelations](BaselineRelations.lean) | Check the independent secret and error laws, the matrix transform, the public equation and the systematic Module-SIS condition at every root. |
| [BaselineOrdinary](BaselineOrdinary.lean), [RoundedWire](RoundedWire.lean) | Separate the ordinary verifier's actual setup data from the private simulation. Identify the byte score for a reader without signing access. |
| [BaselineSetup](BaselineSetup.lean), [BaselineReady](BaselineReady.lean) | Preserve the setup acceptance pattern, bound the probability of failure and prove the conditional score identity. |
| [BaselineComparison](BaselineComparison.lean), [BaselineMargin](BaselineMargin.lean) | Compare against all three independent games under explicit realization predicates and calculate the remaining work under a common time-to-success assumption. |

Run `python3 tests/baseline.py` for the independent finite and arithmetic checks.

## Strong unforgeability under one key

[The comparison](../docs/strong-comparison.md) treats a new valid packet as a win, including a second signature on the same message. The quantum theorems below use a new pair of frame and reconstructed commitment as their intermediate event. Only successful replies enter that history. The older classical games retain their original request histories.

| Lean modules | What they establish |
| --- | --- |
| [HonestVerification](HonestVerification.lean), [VerificationPoint](VerificationPoint.lean) | Successful modeled signing passes the byte verifier. The simulator writes at the reconstructed point. |
| [IssuedIndex](IssuedIndex.lean) | Membership of a full challenge input agrees with the existing override index, including repeated writes. |
| [StrongVerdict](StrongVerdict.lean), [StrongPackets](StrongPackets.lean) | The strong verdict excludes exactly issued packets after canonical parsing. A new message implies a new point, which implies a new packet. |
| [CommitmentBinding](CommitmentBinding.lean), [StrongStandard](StrongStandard.lean) | Distinct valid replies at one point yield a nonzero systematic Module-SIS relation within the Dilithium radius. |
| [StrongGame](StrongGame.lean), [StrongMatrix](StrongMatrix.lean) | Preserve valid histories and split the game. Exposing the uniform matrix preserves the entire joint law. |
| [StrongPlayer](StrongPlayer.lean), [StrongWork](StrongWork.lean) | A separate matrix game allows private draws, gates, measurements and vector outputs. Check the score identity and path reservation. |
| [StrongComparison](StrongComparison.lean), [StrongSecurity](StrongSecurity.lean) | Compare success with ordinary key-only verification or three lattice games. Check the no-signing case, conditional work bounds and an illustrative success transfer. |

Run `python3 tests/strong_comparison.py` for independent checks of the cases, constants and resource arithmetic.

## Packet recovery and raw SHAKE queries

[WireComparison.comparison](WireComparison.lean) transfers the stream bound to strategies using byte-encoded public keys, canonical payloads and raw input queries. [WirePacket.signedRound](WirePacket.lean) proves recovery for every accepted attempt. [The wire guide](../docs/wire-proof.md) describes the limits. Run `sh proofs/check.sh --wire` to add the executable C, Lean and Python comparisons.

| Lean modules | What they establish |
| --- | --- |
| [WireRadix](WireRadix.lean), [WireFrame](WireFrame.lean) | Exact byte capacities, valid tags, canonical conversion and rejection of high carries |
| [WireInput](WireInput.lean), [WireDispatch](WireDispatch.lean) | Seven SHAKE input layouts, total dispatch, injectivity and a separate stream per unrecognized input |
| [WireOracle](WireOracle.lean), [WireGame](WireGame.lean), [WireComparison](WireComparison.lean) | Agreement of internal reads with raw lookups, state and score preservation, and the single-test bound |
| [WireResponse](WireResponse.lean), [WireHint](WireHint.lean), [WireSignature](WireSignature.lean) | Response and sparse hint round trips, a canonical 3,309-byte parser and unique payload recovery for a fixed tag |
| [WirePacket](WirePacket.lean) | Correct recovery after successful modeled attempts and the exact score of submitting only the tag and signature bytes |

## Direct quantum forgery bound

[QuantumTarget.comparison](WireTarget.lean) gives a second bound on the same raw game. It uses a seed-based SelfTargetMSIS term, one full-column Module-LWE test, digest collision success and the same setup and signing loss. Read the [hardness analysis](../docs/quantum-hardness.md) for the exact oracle and resource assumptions. Run `python3 tests/quantum_target.py` for independent numerical checks.

| Lean modules | What they establish |
| --- | --- |
| [QuantumTarget](QuantumTarget.lean), [PolynomialTarget](PolynomialTarget.lean) | Original seed, actual syndrome, response bound and a smaller error bound at every unmarked position |
| [QuantumTargetReader](QuantumTargetReader.lean) | Exact transfer on the fresh-digest branch and preservation of the quantum client's query and trial limits |
| [WireTarget](WireTarget.lean), [WireTargetBudget](WireTargetBudget.lean) | Decision gap after mixing, the raw comparison and two conditional security statements |
| [PublicSupport](PublicSupport.lean) | For every matrix the rounded-key distributions have statistical distance greater than $1-2^{-6431}$ |
| [QuantumTargetChecks](QuantumTargetChecks.lean) | Measured retry strategy, seed and mark failures, and endpoints |

## Work and input access

The [resource schedules](../docs/resource-bounds.md) quantify simulation overhead at explicit prices. The [coefficient-query argument](../docs/input-queries.md) combines paper proofs with the checked components below. Run `python3 tests/resource_bounds.py` to check the arithmetic independently or add `--report` to price a workload.

| Lean modules | What they establish |
| --- | --- |
| [ResourcePaths](ResourcePaths.lean), [ResourceBudget](ResourceBudget.lean) | Charges along each path of both clients, the half-success implication with these charges and numerical budgets |
| [ResourceViews](ResourceViews.lean) | Reversible scan, indexed insertion, most recent value, node and address bounds |
| [ResourceSampling](ResourceSampling.lean) | Agreement after 49 accepted positions, tail count at 504 index bytes and union arithmetic |
| [OddChallenge](OddChallenge.lean), [ColumnBound](ColumnBound.lean) | Integer injectivity, uniqueness within bins and counting for a bounded classical summary of the actual target column |
| [GateCone](GateCone.lean) | At least 26,700 two-wire gates for a deterministic seed-target circuit reaching $7/32$ with separate outputs |
| [InputQueries](InputQueries.lean) | Integer inequalities used by both coefficient-query arguments |

## Conditional 128-bit work theorems

The [work theorem guide](../docs/conditional-128.md) distinguishes a constant-success work threshold from a small forgery probability. The computational premises, implementation costs and external ideal digest bound are explicit. Run `python3 tests/conditional128.py` to check the numbers and a structured example independently.

| Lean modules | What they establish |
| --- | --- |
| [FullColumnGame](FullColumnGame.lean), [FullColumnKeys](FullColumnKeys.lean) | Keep the structured key and forward to an ordinary verifier with the true high and low components supplied to the reader |
| [FullColumnLoss](FullColumnLoss.lean), [FullColumnWork](FullColumnWork.lean) | Combine the digest estimate with both simulation errors and check the indexed work and space reservations |
| [Conditional128](Conditional128.lean) | Conditional work and probability implications for the ordinary full-column reader and a second read price |
| [DirectPlayers](DirectPlayers.lean), [Direct128](Direct128.lean) | Identify the two direct clients with independent lattice games and prove the alternative conditional work theorem |

### Ordinary verification with only the rounded key

The [comparison guide](../docs/rounded-bridge.md) gives the exact difference for one reader, identifies the ordinary byte verifier, and states the two alternative work thresholds. Run `python3 tests/rounded_bridge.py` for rational checks. The `--wire` suite also checks separate messages and signatures with an OpenSSL CLI supporting ML-DSA-65.

| Lean modules | What they establish |
| --- | --- |
| [RoundedReader](RoundedReader.lean), [RoundedGap](RoundedGap.lean) | Pair a full-column reader with a randomized public-key reader and prove the exact difference in ordinary success |
| [RoundedSeed](RoundedSeed.lean), [OrdinaryBytes](OrdinaryBytes.lean), [RoundedWire](RoundedWire.lean) | Read an ideal seeded public key and verify an explicit framed message and signature on every compiled path |
| [RoundedWork](RoundedWork.lean), [Rounded128](Rounded128.lean) | Bound the added reservation, prove the one-run implication and eliminate the low-column difference at zero attempts |
| [RoundedMoments](RoundedMoments.lean), [RoundedFilter](RoundedFilter.lean), [RoundedTradeoff](RoundedTradeoff.lean) | Bound the four-run test conditional on the same oracle and price four initializations |
| [RoundedEndpoint](RoundedEndpoint.lean) | Connect the prior stream reader, prove the setup-only bound with zero attempts and state the separate small-probability result |

## Shared ideal streams and finite buffers

Start with [StreamComparison.comparison](StreamComparison.lean) and the [stream proof guide](../docs/stream-interface.md). A query can superpose typed inputs and output lengths. Count two setup probes and one challenge read per outside call. The $2^{-133}$ error allowance permits $2^{59}$ such calls and $2^{104}$ signing attempts per path. A fatal error stops the forgery experiment without a win.

| Lean modules | What they establish |
| --- | --- |
| [StreamTable](StreamTable.lean), [StreamView](StreamView.lean) | Joint conditional sampling at all seeds and indices, consistent prefixes, and the shared challenge expansion fold |
| [StreamRoute](StreamRoute.lean), [StreamGame](StreamGame.lean) | State and score preservation, query budgets and the raw-table law |
| [StreamMask](StreamMask.lean), [StreamFinite](StreamFinite.lean) | Residue sampling, exact selected offsets on success and the fail-closed bound |
| [StreamMonitor](StreamMonitor.lean), [StreamAlarm](StreamAlarm.lean), [StreamOverflow](StreamOverflow.lean) | First challenge overflow, including adaptively chosen signing requests in the seeded game |
| [StreamMoment](StreamMoment.lean), [StreamBall](StreamBall.lean), [StreamBuffers](StreamBuffers.lean) | Integer moment bounds for each finite buffer and the adaptive estimate $T2^{-321}+2^{-918}$ |
| [StreamComparison](StreamComparison.lean) | One decision test over all auxiliary samples and explicit key-only and collision terms |

Run `python3 tests/stream_interface.py` for independent numerical and encoding checks.

## Ideal seeded key generation

The [seeded proof guide](../docs/seeded-proof.md) explains the game in `LatticePost.Seeded`. Start with [SeedChecks.byteBound](SeedChecks.lean). The root table gives a 128-byte answer for each 32-byte seed. Matrix and short-vector expansion use separate ideal tables. On every path count at most $2^{125}$ combined setup and challenge reads including verification, at most $2^{60}$ setup reads among them, and at most $2^{104}$ signing attempts. Signing and setup errors together cost at most $2^{-133}$. Ordinary forgery, the paired decision advantage and collision success remain explicit.

| Modules | What Lean checks |
| --- | --- |
| [SeedEnergy](SeedEnergy.lean), [SeedMoment](SeedMoment.lean), [SeedLookup](SeedLookup.lean) | Bound the sum of state differences and the sum of their squared lengths through coherent reads and measurements, including branches with zero mass. |
| [SeedStrategy](SeedStrategy.lean), [SeedAdaptive](SeedAdaptive.lean) | Translate setup reads into the earlier game with fixed background tables. Induct on the entire strategy to bound a change at a hidden address by $4k^2$ divided by the address count. |
| [SeedSetup](SeedSetup.lean), [SeedTransfer](SeedTransfer.lean) | Swap entries in the full joint distribution. Remove the private root entry first, then the short-vector entry, retaining the public matrix replacement. |
| [SeedComparison](SeedComparison.lean), [SeedBudget](SeedBudget.lean) | Prove the public reader's seeded score, combine the games, and verify the $2^{60}$ and $2^{125}$ setup budgets. |
| [SeedBytes](SeedBytes.lean), [SeedWords](SeedWords.lean), [SeedChecks](SeedChecks.lean) | Parse the entire root table, verify conditional replacement for individual polynomial prefixes and instantiate an adaptive example with both hidden roles and retry. |

The seeded result supplies the underlying game for the shared stream theorem above. Run `python3 tests/seeded_setup.py` for exact synthetic checks.

## Quantum forgery comparison

[The comparison guide](../docs/quantum-forgery.md) explains the one-key game, assumptions and limits. In `LatticePost.QuantumForgery`, [QuantumComparison](QuantumComparison.lean) proves `comparison` for a normalized finite strategy across the 33 profiles. At most $2^{125}$ outside reads including verification and $2^{104}$ signing attempts are allowed on every path. Success is bounded by ordinary key-only success plus twice one decision advantage, the collision event and $2^{-918}$. The theorem derives the game transitions from their definitions.

| Modules | What Lean checks |
| --- | --- |
| [QuantumFlag](QuantumFlag.lean), [QuantumForgeryGame](QuantumForgeryGame.lean) | Embed the search in a space with one extra bit. A counted verifier read gives exactly the score for new verification points. |
| [QuantumReader](QuantumReader.lean), [QuantumPartition](QuantumPartition.lean) | A read-only client handles private overrides coherently. Untouched challenge inputs forward the same signature. A winning new point at a touched input gives a digest collision. |
| [QuantumLift](QuantumLift.lean), [RoundLift](RoundLift.lean) | The public reader draws one lift. Under a uniform column its score plus the charged collision event equals full simulation success. |
| [QuantumReal](QuantumReal.lean), [QuantumComparison](QuantumComparison.lean) | Apply the adaptive signing theorem at each fixed witness. Prove the complement, paired decision score, comparison and conditional half-success alternative. |
| [QuantumSpecial](QuantumSpecial.lean), [QuantumCollision](QuantumCollision.lean) | Exact no-signing transfer for each table, averaging independent settings before taking the decision gap, and a reduction using a client that outputs only two frames. |
| [QuantumForgeryChecks](QuantumForgeryChecks.lean) | Exercise interference, repeated overrides, retry and final submission. The fifth read is necessary for verification. |

Run `python3 tests/quantum_forgery.py` for separate small differential checks. The verifier uses mathematical signatures and symbol frames. The proof leaves the actual difficulty of ordinary forgery, the decision problem and digest collisions open.

## Adaptive quantum signing simulation

[The proof guide](../docs/quantum-simulation.md) gives the statement and derivation. The namespace is `LatticePost.Adaptive`. The theorem `signingSimulation` compares two actual game evaluations. Its hypotheses require an energy bound on the initial state and a budget on every path. There are no assumed changes in score between intermediate games.

| Modules | What Lean checks |
| --- | --- |
| [QuantumMean](QuantumMean.lean), [QuantumPotential](QuantumPotential.lean) | Uniform means, bijective swaps and a squared-distance bound that adds across measured branches. |
| [QuantumLayers](QuantumLayers.lean), [QuantumPlay](QuantumPlay.lean) | Coherent reads and classical signing reads, finite measured strategies, clock and trial limits, evaluation and the exact simulator identity for an adaptive continuation. |
| [QuantumTail](QuantumTail.lean), [QuantumSwitch](QuantumSwitch.lean) | Future successful writes preserve agreement off the changed point. A table swap restores the original table on acceptance and bounds the remaining test on rejection. |
| [QuantumHistory](QuantumHistory.lean), [QuantumAdaptive](QuantumAdaptive.lean) | Average with the original table-dependent state, split signing branches and induct over the entire strategy. `fixedMatrix` uses the worst point mass for that matrix. |
| [QuantumSimulation](QuantumSimulation.lean), [QuantumCertificate](QuantumCertificate.lean) | Complement terminal outcomes, apply the 33-profile matrix average and instantiate the scalar interface over ordered fields. `signingSimulation` gives both directions with error at most $2^{-918}$ for at most $2^{104}$ attempts and $2^{125}+2^{104}$ combined reads and attempts. |
| [QuantumChecks](QuantumChecks.lean) | A four-coordinate interference example using an answer-controlled permutation, measurement-dependent request, early success and a retry. `exactLimits` proves the necessary and sufficient counters for this test. |

The initial state and strategy may depend on the expanded matrix. They cannot depend on the initially uniform challenge table. The signing simulator uses the full unrounded relation. This comparison alone provides no upper bound on the probability of forgery in that game.

## Hidden quantum queries

The [broader quantum comparison](../docs/quantum-comparison.md) discusses the following results alongside the adaptive seeded proof. The proofs use only the standard library.

- [HiddenQuery](HiddenQuery.lean) models the real part of an inner product, adjoints, norm contractions and address projections. `Slot.support` restricts the changed action to the selected block. `family` bounds the sum for different test vectors of total squared length at most one. `common` proves the quadratic bound for one shared vector. `hiddenPrefix` proves a one-sided bound of $4q^2$ on the sum of probability differences over hidden locations, before dividing by their count.
- [HiddenWeights](HiddenWeights.lean) restricts changes to the positive contributions and proves `weighted` for arbitrary weights between zero and $p$. This gives the one-sided bound $4q^2p$ without normalizing on a private rejection event.
- [QuantumOracle](QuantumOracle.lean) constructs the address projections, inner product, complementary tests and query operations on finite coordinates. `twoSided` proves both signs of the weighted estimate. A call uses a shared energy-preserving gate with an adjoint and right inverse, then an address-preserving involution. The alternate permutation agrees off its selected block.
- [QuantumRejection](QuantumRejection.lean) uses the actual `Wide.honest` check and `Wide.point`. `regroup` counts rejected draws at each address. `rejectedAverage` combines the two-sided estimate with `Wide.averagePeak`, bounding one hidden rejected write by $4J^2/2^{2301}$ on averaging over expanded matrices and fresh masks. The continuation has a fixed schedule of $J$ calls and receives no extra draw-dependent information.
- [QuantumAnnouncement](QuantumAnnouncement.lean) proves a squared-distance bound for prefixes and an adaptive selection inequality for a partition of the state into classical branches. The event may depend on the announced draw. Branch states retain their original probability mass.
- [QuantumProgramming](QuantumProgramming.lean) implements a read as a response controlled by one table entry. `relocate` swaps the selected entry with a fresh seed in the uniform sum for each fixed branch and draw. `programmingAverage` proves a one-sided bound $1/s+4sJ^2/2^{2301}$ for the first change at a single adaptive instruction with $s>0$. It uses the concrete uniform table, bundle space, message-dependent point and 33-profile peak. This is a separate, weaker bound than the cited adaptive reprogramming theorem.
- [QuantumBudget](QuantumBudget.lean) verifies the paired-test algebra given its score relations, the success alternative and the cross-multiplied numerical allocations for both estimates. It also checks the source-size inequality for the [randomness discussion](../docs/production.md#why-the-random-generator-needs-its-own-analysis).

The adaptive tree proof above handles composition directly. General circuit compilation, the digest collision estimate and concrete resource costs remain open. The stream extension above treats private challenge-buffer failure separately. The [synthetic tests](../tests/quantum_budget.py) use exact fractions. The finite-query proof does not imply a computational estimate for a particular generator or hash.

## Larger payloads and global attempt budgets

The [larger-payload analysis](../docs/wide-profiles.md) has its own game in the `LatticePost.Wide` namespace. Use a single expanded key and a classical random oracle. Each branch has at most $Q$ outside reads and $T$ attempts. A caller can change profiles, issue queries or stop after seeing a generic rejection. The game includes ordinary capped requests as strategies. The expanded matrix average and all trial counts include unused draws.

| Module | What Lean checks |
| --- | --- |
| [WideProfiles](WideProfiles.lean) | `sizes` covers all even radices 2 through 64 and radix 512. `marginal` swaps one vector out of a product of unequal spaces. `averagePeak` uses the two NTT rank theorems and bounds the adaptive mean peak below $2^{-2301}$. |
| [WideSimulation](WideSimulation.lean) | `scoreEq` checks the fresh-seed simulator including its writes. `simulation` uses the classical oracle comparison and bounds the real-to-simulated gap by $T(2Q+T)2^{-2301}$. `exampleBudget` checks the $2^{-2092}$ stress-test bound. |
| [WideReduction](WideReduction.lean) | `Model.transfer` counts short pairs and uniform full columns separately, with one public test and the same auxiliary randomness in both experiments. |
| [WideRecovery](WideRecovery.lean) | `keyRecovery` bounds recovery of a short witness by simulation error, a decision advantage and the uniform counting term. The strategy can choose arbitrary mask-box endpoints and digests. |
| [WideForgery](WideForgery.lean) | `partition` and `splitCount` track the original table outside requested digests. `forgery` bounds fresh-frame success by simulation, a second decision advantage, digest collision and the seed-based self-target score. Every attempted frame enters the history. |
| [WideChecks](WideChecks.lean) | `uniqueWord` checks uniqueness of a submitted symbol frame at fixed profile and response. `slowProfiles` verifies the two numerical inequalities for the $2^{40}$-attempt union bounds. |

The forgery game takes an explicit symbol word and checks its interval membership. It permits all digit vectors. The [independent tests](../tests/wide_profiles.py) check byte capacities, unused words, hash input lengths and finite costs. The [wire extension](../docs/wire-proof.md) maps byte-level strategies to the quantum comparison. The job-success union bound and the larger-profile applications of the classical forking argument remain separate. Runtime, real randomness, timing leakage and concrete hardness remain open. The original proofs below retain their original parameters.

## Sampling and recovery

[LatticePost.lean](LatticePost.lean) uses integer bounds and bijections of finite sets of draws. Lean does not enumerate the full key or signature spaces.

| Draft | Lean declarations | Scope |
| --- | --- | --- |
| §2 | `uniqueSource`, `fixedHash_injective` | For a bounded shift, each target has one source. Even with a mask-dependent hash, the same seed and response force the same mask. |
| §2 | `recoverSymbol`, `recoverHigh` | The intervals decode correctly for all three profiles. Given the residual identities and guards, the rounded digit is recovered across modular wraparound. |
| §3 | `profiles`, `plansExist`, `plansNonempty` | Under independent uniform seeds and masks and a common postcheck, all observable events on the return value and retry count have equal counts, including exhaustion at 512 attempts. |
| §3 limit | `BoundaryExample.maskDependent` | In a four-draw example, choosing the shift from the mask changes the gate count from two to three. The example rules out dropping independence without an argument. |
| §5 | `ClassicalStep.freshRead`, `priorHit`, `rejectedWrite` | Local classical oracle changes, given a prefix determined by prior reads, a bound on input multiplicities and a continuation independent of a rejected draw's private data. |

[SixCodec.lean](SixCodec.lean) proves the round trip and canonical decoding of all 413-byte integers as 1,280 base-six digits. [LatticePost.lean](LatticePost.lean) also proves the capacity inequality in `sixCapacity`. The abstract game covers all symbol vectors, including unused base-six codewords. The [model](../docs/security-proof.md#1-model-and-security-games) explains the restriction to valid payloads.

## Is the interval check optimal?

The [rejection analysis](../docs/rejection-limit.md) compares bounds on the interval check before the other signing tests. The centered nonuniform analysis in §4 is a paper argument with exact arithmetic checks in Python.

- [GateLimit.lean](GateLimit.lean) proves `exactLimit` for arbitrary count arrays under pointwise domination for every bounded shift. It checks the flat arrays and the strict numerical bound for nine bits per coefficient.
- [OverlapLimit.lean](OverlapLimit.lean) proves `uniformLimit` from coverage counts and an upper bound on mean fractional overlap. The total variation interpretation, the application of Hölder to the actual shifts and the reduced-margin coupling are paper arguments. [The tests](../tests/rejection_limit.py) check the numerical inequalities and small examples.

Neither theorem says every secure signer needs this check.

## How often can a commitment occur?

For a fixed matrix, choose any profile, any message and any target commitment. Consider the fraction of masks that produce that target **before rejection**. Section 4 bounds the average of this fraction over a uniform matrix, even when all three choices depend on the matrix.

**Both rank properties are proved for all three profiles.** [MatrixRank.lean](MatrixRank.lean) combines them in `expandedPointMass`. For uniform expanded NTT matrices and uniform mask offsets the mean probability is strictly below $2^{-2303}$. The choices of profile, output translation and target can all depend on the matrix. This is a pre-rejection average. It gives no bound of that size for an individual fixed key.

[PointMass.lean](PointMass.lean) multiplies out the denominators to use natural numbers. Its intermediate theorem `pointMass` takes two counting hypotheses. The following modules supply both for the concrete model.

- `digitDistance` and `translated` show that the square of a target count is bounded by the number of close ordered pairs. Translation cancels, so this bound works for every message.
- [Counts.lean](Counts.lean) proves the sum over common-zero patterns in `averageClose`, the average-of-squares inequality in `squareSum` and the three-profile calculation in `threeProfiles`. Each profile keeps its own count of masks.
- `numeric` checks the strict numerical inequality with kernel arithmetic. `numericLimit` shows that the same estimate is too large to certify $2^{-2304}$. The actual maximum could be smaller. `slotResidue` and `maskSize` check the coordinate injection and minimum width used in the model.
- `hintDistance` separately checks the §7 error bound of 523777 for either value of a hint bit, including a hint that an honest signer would never generate.

The two counting bounds in `ProjectionBounds` concern the number theoretic transform (NTT). For a difference with exactly $d$ common zero positions across the five polynomials, they bound the fraction of pairs in that pattern by $175089^{-5d}$ and the fraction of close matrices for a fixed pair by $(1047553/8380417)^{6(256-d)}$. Both counts follow from the coordinate properties below. Neither uses signatures observed in the experiments.

### Evaluation and interpolation

[Modulus.lean](Modulus.lean) proves the divisor and cancellation facts for 8380417. It checks that the 256 points $1753^{2\,\mathrm{BitRev}_8(i)+1}$ from [FIPS 204 §2.5](https://doi.org/10.6028/NIST.FIPS.204) are distinct roots of $X^{256}+1$. These computations reduce in the Lean kernel.

[Interpolation.lean](Interpolation.lean) proves `determine` by synthetic division. The highest $256-d$ coefficients and the values at any $d$ distinct evaluation points determine a polynomial. Taking all 256 points gives an injection, hence a bijection on the finite space. The proof defines the mathematical inverse by unique existence. This does not check a particular butterfly implementation.

### From algebra to counts

[Ranks.lean](Ranks.lean) proves both counting bounds given two **coordinate separation** properties. Its `pointMassFromRanks` theorem uses all $8380417^{7680}$ matrices and all three full uniform mask boxes. [Space.lean](Space.lean) proves the enumerations have the required sizes and no duplicates. It counts by injection, so the checker never materializes those spaces.

| Coordinate property | What Lean derives from it |
| --- | --- |
| `MaskRank` — with the second mask and the pattern fixed, some $1280-5d$ entries of the first mask determine the rest. | `sourceCount` counts pairs using the whole second mask and only those entries of the first. |
| `MatrixRank` — for a fixed mask pair, some $7680-k$ matrix entries and $k=6(256-d)$ selected image differences together determine the matrix. | `matrixCount` uses only 1047553 possibilities for each of those $k$ differences on the proximity event. |

[MaskRank.lean](MaskRank.lean) proves `maskRank160`, `maskRank320` and `maskRank413` for the actual evaluation pattern, including the all-zero and no-zero cases. For each of the five mask polynomials, keep the highest $256-d$ coefficients. At the $d$ common zeros, the two candidate masks must both agree with the fixed second mask. Interpolation gives equality in the field, and each mask width is smaller than the modulus, so equality of offsets follows.

[MatrixRank.lean](MatrixRank.lean) proves `matrixRank160`, `matrixRank320` and `matrixRank413`. The expanded matrix is stored in NTT order, as in the signer's row dot products. The masks and output are in coefficient order. Write $h=256-d$.

1. For each active frequency, choose a column where the two transformed masks differ. In each of six rows retain the other four entries. At each common zero retain all five.
2. Read the highest $h$ coefficients of each output difference. At the $d$ common zeros the transformed difference vanishes. Interpolation determines each full output difference.
3. At an active frequency the four retained entries give the same terms for any two candidate matrices. Cancel the nonzero mask difference in the remaining term to identify the omitted entry.

This retains $7680-6h$ matrix coordinates and reads exactly $6h$ output coefficients. In particular, equal masks require no output reads. The theorem uses all 7680 uniform field entries. It does not replace that distribution with a short seed.

### Applying the result to the input intervals

[Translation.lean](Translation.lean) proves `intervalPointMass` for the masks themselves. In each coordinate, `draw` takes the lower endpoint, subtracts 196, adds the uniform offset and reduces modulo 8380417. The lemma `translatedHigh` proves that this shift before matrix multiplication gives the same high digits as adding the image of the shift after multiplication.

The final theorem allows the lower endpoints, profile and target to depend on the entire expanded matrix. It counts the masks producing the selected high digits directly. It has no rank, linearity or probability-bound hypotheses.

## Adaptive classical simulation

**The classical part of Theorem 1 is verified in the expanded-key random-oracle model.** The entry point is [`classicalSimulation`](Theorem1.lean). Fix any adaptive binary test with $Q=q_H+1$ external hash queries including final verification and at most $q_S$ signing calls. Write $T=512q_S$. The difference between its probabilities of returning true in the real and simulated games is at most

$$
\min\{1,\ T(2Q+T)e\},\qquad
e^2=3\left((1047553/8380417)^6+175089^{-5}\right)^{256}.
$$

The Lean statement uses integer counts. For a gap $d$ in winning counts, common sample size $N$ and $C=T(2Q+T)$, `claimed` proves $N>0$, $d\le N$ and $d^2\,\mathrm{den}\le (NC)^2(2\,\mathrm{num})$, where $e^2=2\,\mathrm{num}/\mathrm{den}$. This avoids approximation or division by zero. `numericalCorollary` also gives the simpler bound $d\,2^{2303}\le NC$.

### Model and limits

- The matrix is uniform in expanded NTT coordinates. The independent random oracle maps a 64-byte digest and 1536 four-bit digits to a 48-byte seed. This represents the 832-byte input as a pair, without a byte codec.
- A request supplies the digest, the profile and arbitrary interval lower endpoints. This includes all three framed-message profiles. The challenge expansion is any fixed function from seeds to 49 signed monomials. The proof works even if terms repeat.
- `Client` can switch profiles, repeat messages and choose a different next operation for every observed answer. Each atomic signing call reports the attempt count and either a mathematical signature or failure. Private masks, failed-attempt data and the final oracle table are inaccessible. `fitsExpand` derives the total attempt budget from the request cap.
- `Environment` can depend on the expanded matrix and include the secret for scoring. Finite lists of environments mix independent setup and client randomness before the random table is drawn. The two experiments use the same test and setup distribution.
- The simulator requires the **full** relation $t$. This is a premise of the reduction. It does not provide a way to compute $t$ from the rounded public key. The table enumeration describes probabilities and is never a signing algorithm or an efficiency proof.

### From local changes to adaptive tests

[Classical.lean](Classical.lean) proves `fixedSetup` for a decision tree with at most $Q$ external reads and $T$ signing attempts on every path. Queries and messages can depend on earlier replies. Each rejection gives the same failure symbol, so the continuation learns no private data from a rejected attempt. An early stop counts every unused random tape.

For a fixed setup, let $B$ bound the number of draws hitting any one oracle input out of $N$ equally likely draws, uniformly over messages. The absolute probability difference between real reads and fresh challenges with writes only on success is at most $T(2Q+T)B/N$.

- `exchangeCount` swaps a fresh oracle cell with an independent seed, preserving the weighted history.
- `suffix` bounds the effect of a rejected write while allowing later adaptive reads and simulated overwrites.
- `adaptive` composes these steps by induction. Each prior private signing read is counted. No proof step divides by a rejection probability.

[Setup.lean](Setup.lean) supplies the full finite random oracle, all three mask profiles and the matrix average. Each attempt draws three mask vectors and ignores the two unused ones to give every branch the same denominator. For each matrix, `peak` takes the worst hit count over all requests and target inputs. `averagePeak` bounds the square of the sum of these maxima via the verified projection counts from §4. The proof never assumes that the target or the message is independent of the matrix.

The `freshAverage` theorem gives the §5 bound for real reads versus independent seeds with writes only on success. It uses the full expression for $e^2$, without rounding it to a power of two. The equality to the public simulator is proved separately below.

### The public residual

[Residual.lean](Residual.lean) constructs $t=As_1+s_2$ modulo $q$ from any two short secret vectors. It models multiplication by a signed monomial as iterated negacyclic rotation. `actionSmall` proves the bound of 196 for 49 signed terms, and `actionSpec` proves their pointwise NTT action. Using `dotScale`, the theorem `residualEq` proves $Ay-cs_2=Az-ct$ modulo $q$ for every mask and challenge, with $z=y+cs_1$.

### Equality with the public simulator

[Simulator.lean](Simulator.lean) defines separate honest and simulated attempts. The simulator takes $A,t$ and the public challenge expansion. It uses the output-box gate, then computes the residual, low-bit guard, correction bound and hint-weight test. `programPoint` proves the recovery of the exact high digits on success. `stepEq` compares both the returned value and the full table update after the bijection of random draws. `scoreEq` lifts this equality to every adaptive test. [Theorem1.lean](Theorem1.lean) then composes this equality with `freshAverage`, the retry cap and mixing over independent coins.

[GameChecks.lean](GameChecks.lean) checks the semantics on small examples. In one, a previous read lets the client distinguish the two games in aggregate. In another, an erroneous write on rejection changes the final test result. It also checks adaptive branching and the distinction between success on the last trial and exhaustion.

## Classical key recovery

**The classical part of Theorem 2 is verified in the same expanded-key model.** [`classicalKeyRecovery`](Theorem2.lean) bounds the probability of returning *any* short vector $s$ whose centered error $t-As$ is also short. The original signing vector qualifies. The bound is

$$
\Pr[\text{recovery}] \le \Delta_{\rm sim} + D_{\rm MLWE}
  + \frac{9^{2816}}{8380417^{1536}}.
$$

The first term is the simulation bound above. The second is the absolute difference in acceptance probabilities of **one specified public test** on a structured and a uniform input. Lean proves the inequality without assuming this difference is small. To infer a small recovery probability one still needs a hardness assumption for this test and an analysis of its cost.

### What the test can see

- [Witness.lean](Witness.lean) proves that the $9^{2816}$ tuples correspond bijectively to pairs of short vectors. The test checks the two coefficient bounds directly. `valid_iff` identifies passing candidates with the first components of pairs mapping to $t$.
- [Distinguisher.lean](Distinguisher.lean) fixes the auxiliary functions and strategy coins independently of the input. A strategy sees $A$ and even the full $t$, makes at most $q_H$ hash queries and $q_S$ signing calls on any path, then gives up or returns a candidate. Only the public test decides whether that candidate wins.
- `structuredEq` identifies this test on $(A,As_1+s_2)$ with the simulated side of Theorem 1. On independent uniform $(A,t)$, `decisionZero` rules out success whenever $t$ has no short witness. `uniformBound` then uses [the image count](Bounds.lean) for each fixed matrix. It requires neither injectivity nor a simulation guarantee on uniform inputs.

### Reading the counts

Let $W=9^{2816}$, $R=8380417^{1536}$, and let $P$ count choices of independent coins, matrix, oracle table and signing tapes. Write $N=PW$.

| Experiment | Successful draws | Total draws |
| --- | --- | --- |
| Real signing with a uniform short pair | $H$ | $N$ |
| Public test with the same input distribution | $L$ | $N$ |
| Public test with an independent uniform relation | $U$ | $PR$ |

Theorem 1 gives $|H-L|/N\le\Delta_{\rm sim}$. The image count gives $U\le N$. With common denominator $NR$, `advantage` is the numerator $|LR-UW|$. Theorem 2 applies `claimed` to the excess $\max(0,HR-(|LR-UW|+NW))$ over that denominator. `numericalRecovery` also gives the version with simulation loss $T(2Q+T)2^{-2303}$. The counting term $W/R$ is below $2^{-26399}$.

[RecoveryChecks.lean](RecoveryChecks.lean) instantiates the theorem with an adaptive hash query followed by one signing call. It checks centered errors at $\pm4$ and $\pm5$, rejects an oversized candidate even with zero error, and proves equality of real and simulated counts when $q_S=0$.

## Classical fresh-message forgery

[§7, Theorem 3](../docs/security-proof.md#7-from-simulation-to-key-recovery-and-forgery-bounds) now has a Lean proof of the classical probability inequality. The entry point is [`classicalForgery`](Theorem3.lean).

$$
\Pr[\text{fresh-message forgery}]
\le \Delta_{\rm sim}+D_{\rm MLWE}+P_{\rm coll}+P_{\rm ST}.
$$

Here $D_{\rm MLWE}$ is the gap of the **forgery** test on the two input distributions. The key-recovery test has a different gap. The last two terms count wins in specific experiments on a uniform six-column matrix. No term assumes that a computational problem is hard.

### What counts as a win

[ForgeryGame.lean](ForgeryGame.lean) takes a profile and mathematical signature. The verifier decodes the payload symbols from $z$. The two lemmas `decodeBox` and `decodedBox` connect that operation to the interval boxes in both directions. A win requires a fresh frame, bounded response, hint weight at most 55 and the correct 48-byte challenge seed. Signing calls enter the history even on exhaustion. The final verification gets one additional challenge query.

Each frame consists of a profile and 1280 symbols. The digest function has a fixed public prefix during a run. At this level two different frames represent different digest inputs. The proof leaves the injective byte encoding and the actual JavaScript parser outside the model.

### Why the two outcomes cover every simulated win

In [Overlay.lean](Overlay.lean), `stepOutside` proves that one simulated attempt can change the oracle only under the request's digest prefix. The invariant `Safe` relates the current table to the original table after any number of retries or overwrites.

1. When a previous request has the winning digest, `evidence` returns that frame and the newly decoded frame. Freshness makes them distinct. The collision judge checks both their inequality and digest equality.
2. Otherwise the final verification input has its original oracle value. [Target.lean](Target.lean) derives the equation $u+Az+bc=\alpha w$ modulo $q$ for the sixth column $b=-t$. It proves the norm bound 724481 and checks $c=F(H(\mu,w))$ against the **original** oracle. The proof permits any Boolean hint accepted by verification.

The strategy never sees the original table as a separate input. `overlaySplit` proves equality of the winning counts, including both adaptive queries and all signing attempts. The two outcomes are disjoint.

### Putting the probabilities together

[Theorem3.lean](Theorem3.lean) uses the same $W$, $R$, $P$ and $N$ as Theorem 2. It applies Theorem 1 to the structured experiment. For the uniform experiment it samples five columns in NTT coordinates and one independent column in coefficient coordinates. Negating the last column permutes the sample space. No simulation guarantee on uniform inputs is needed.

Write $C$ and $S$ for the collision and self-target counts, each out of $PR$ draws. The lemma `uniformSplit` proves $U=C+S$. With denominator $NR$ the three terms after the simulation loss have numerators $|LR-UW|$, $CW$ and $SW$. The theorem bounds the remaining positive excess by the simulation loss. `numericalForgery` supplies its power-of-two version.

[ForgeryChecks.lean](ForgeryChecks.lean) checks profile separation, a response in the gap, replay after any request result, both outcome branches, incorrect seeds, excessive hint weight and an adaptive strategy with one call and one external query.

## Classical forking

[Section 8](../docs/security-proof.md#8-classical-alternative-with-an-ordinary-module-kernel-problem) gives a second endpoint for the classical forgery reduction. [`classicalForking`](Forking.lean) proves

$$
P_{\rm ST}^2 \le Q P_{\rm SIS}+Q^2\kappa,\qquad Q=q_H+1.
$$

The theorem `classicalSISForgery` combines this with Theorem 3 and the cap of one. It lets us bound the self-target term using the success probability of a particular solver for the systematic Module-SIS instance, plus the probability that two independent seeds expand to the same polynomial. This alternative still requires the Module-LWE and digest-collision terms. The square root can make the numerical bound substantially weaker.

### What is shared on replay

The proof fixes the matrix, auxiliary functions, strategy and signing tapes. It uses two independent base tables. If the first run succeeds at input $x$, the replay keeps the first table's replies at every input queried **before the first visit to** $x$. Every other input, including $x$, uses the second table. All subsequent reads of a given base input remain consistent.

- [Replay.lean](Replay.lean) proves that replay reaches $x$ with the same strict prefix, and that exchanging suffixes twice restores both tables.
- [Moments.lean](Moments.lean) sums over possible winning inputs and tables. It counts successful completions for each prefix. The suffix exchange gives both moments, and Cauchy–Schwarz on the visited inputs gives joint success at least $P_{\rm ST}^2/Q$.
- [Collisions.lean](Collisions.lean) shows that a visit is independent of the first reply there. It charges a collision at **any visited input** before selecting the winner. This costs at most $Q\kappa$. The selected pair alone need not have collision probability $\kappa$.
- [Kernel.lean](Kernel.lean) and [Solver.lean](Solver.lean) subtract the two answers at the same input. Different challenge polynomials give a last component that is nonzero modulo $q$. The proof checks the kernel equation in every transform coordinate and bounds all coefficients by 1448962. Different seeds or different term lists alone would not suffice.

### Connection to the actual target experiment

[Program.lean](Program.lean) retains the proposed answer at the final verification read. Scoring it recovers the target branch of the existing game. [Freeze.lean](Freeze.lean) converts that program to an adaptive read tree for fixed signing draws. For simplicity it charges one base read even if a programmed reply hides the result. The tree still uses at most $Q$ reads. This proof uses full tables to describe the probability law and makes no claim about the cost of storing them.

[Tapes.lean](Tapes.lean) proves exact equality after averaging over signing tapes, including unused draws. [Forking.lean](Forking.lean) then averages over all settings. With $L$ settings, $N$ possible base tables and $M=256^{48}$ seeds, the counts have these denominators.

| Probability | Numerator | Denominator |
| --- | --- | --- |
| $P_{\rm ST}$ | `total gs targetCount` from Theorem 3 | $LN$ |
| $P_{\rm SIS}$ | `sisCount gs` | $LN^2$ |
| $\kappa$ | `pairCount gs` | $LM^2$ |

The integer inequality is obtained by multiplying through by $L^2N^2M^2$. The two runs share one setting. Sampling an independent expansion function for each run would change the collision term.

### Conditional ideal expansion and checks

The main bound uses the actual equality probability of the modeled challenge polynomials. Separately, [IdealExpansion.lean](IdealExpansion.lean) counts the signed weight-49 words and proves the conditional formula $\kappa=(D+M-1)/(MD)$, where $D=2^{49}\binom{256}{49}$. This assumes a uniform function table to those words and that word equality agrees with polynomial equality. The diagonal accounts for identical seeds. The proof does not identify the concrete expansion with a uniform random function.

[ForkChecks.lean](ForkChecks.lean) checks all 16 ordered table pairs in a two-input example. Three of four first runs win. Six pairs win twice at the chosen point, and all six repeat the reply there. The example illustrates why conditioning on both wins can bias the reply distribution.

### Tighter classical bound

[Section 8.1](../docs/security-proof.md#81-charging-only-the-selected-collision) keeps the collision penalty outside the square root. For each fixed expansion $F$, let $p_*(F)$ be the largest fraction of seeds producing any one challenge polynomial. The bound uses the mean of these maxima over the shared settings.

$$
P_{\rm ST}\le \min\{1,\ Q\mathbb E[p_*(F)]+\sqrt{Q P_{\rm SIS}}\}.
$$

- [Selected.lean](Selected.lean) fixes the first run and counts fresh replies at the selected input. The replay reply is uniform before checking the second win. A first-run loss contributes zero. The actual polynomial multiplicity appears in §8's `selectedFork` before the maximum is taken.
- [TightFork.lean](TightFork.lean) proves `tightClassicalForking` and substitutes the loss into Theorem 3 in `tightSISForgery`. With the notation above, `peakCount gs` is the sum of the largest seed counts over $L$ settings. Divide by $LM$ to obtain $\mathbb E[p_*(F)]$. No balance or independence of the strategy from the map is assumed.
- [TightChecks.lean](TightChecks.lean) verifies the reduction from twelve to six charged pairs in the earlier adaptive example. A separate three-seed case shows why adding $Q\kappa$ outside the square root would be unsound.

### Numerical bound for a uniform random function

For $D=2^{49}\binom{256}{49}$, [FiberMoment.lean](FiberMoment.lean) and [ExpectedPeak.lean](ExpectedPeak.lean) bound the fourth central moment of a single output's seed count, then bound the expected maximum across all $D$ outputs. [IdealFork.lean](IdealFork.lean) checks the integer parameters and proves `idealSISForgery` with additive term $Q(1+2^{-22})/D<Q/2^{225}$. [WordExpansion.lean](WordExpansion.lean) constructs the signed polynomials, proves equality is faithful to the words, and proves existence of the full uniform table space.

These are averages for an independent uniform function shared by both runs. For a concrete fixed expansion the relevant parameter remains its own largest output probability. The result supplies no bound on that parameter for SHAKE and no estimate of Module-SIS hardness.

### Conditional security budgets

[SecurityBudget.lean](SecurityBudget.lean) applies `idealSISForgery` to the actual forgery game. Write $L$ for the number of settings and $N$ for the number of tables. The SIS count has denominator $LN^2$, the digest-collision count $LN$, and both the distinguishing gap and the honest win count $LN\cdot9^{2816}$. The proof keeps these denominators separate.

For $K>0$, `forgeryBudget` assigns $1/K$ each to simulation, the Module-LWE gap, digest collision and the challenge term. It requires $Q P_{\rm SIS} K^2 \le 16$, allowing $4/K$ for the square root. It concludes $P_{\rm forge} \le 8/K$. Lean checks two instances, including the simulation and challenge arithmetic.

| Theorem | $Q,q_S$ each at most | MLWE and collision each at most | SIS at most | Forgery at most |
| --- | ---: | ---: | ---: | ---: |
| `smallProbability` | $2^{64}$ | $2^{-131}$ | $2^{-322}$ | $2^{-128}$ |
| `halfSuccess` | $2^{128}$ | $1/16$ | $2^{-132}$ | $1/2$ |

The last column is conditional on the two preceding columns. See the [work comparison](../docs/security-budget.md) for why the published estimates do not discharge those premises. These results concern the classical expanded-key experiment with ideal uniform expansion. The optional seeded and finite-buffer losses are separate.

### Exposing seeds to a classical client

[SeedBridge.lean](SeedBridge.lean) proves `seedToPolynomial` in a separate adaptive query model. It compares lazy sampling of independent seed and expansion tables with a simulator using a direct polynomial oracle. The simulator can abort when a **new** base input draws an already assigned seed. `afterRead` and `afterExpand` preserve the stored expansion at every prior input. `freshReply` identifies the oracle reply at a new input without an abort.

A client has up to $Q$ seed reads and $f$ expansion calls and can terminate early. It must read the submitted input before it can win. With $M$ seeds and $D$ outputs, both counts have denominator $(MD)^Q D^f$ after padding. `twiceLoss` gives additive probability loss $(Qf+Q(Q-1)/2)/M$. [BridgeChecks.lean](BridgeChecks.lean) checks a case attaining the one-read loss, repeated reads, two distinct inputs, an unread submission and the three numerical caps.

### Direct classical forgery bound

The [§7 application](../docs/security-proof.md#71-direct-polynomial-oracle) uses a restricted version of the same forgery game. A strategy can ask for $H(x)$, ask for $F(v)$ at **any** seed, request a signature or submit one. It gets the same signing results and retry counts as before. It is fixed independently of both sampled tables, as are its auxiliary functions. Earlier theorems that allow a strategy to see the entire expansion table still stand separately.

The new proof follows one witness from the existing game to an independent polynomial oracle.

1. [PolynomialTarget.lean](PolynomialTarget.lean) defines `Strategy` and `Restricted`. Fixing $F$ gives the original `Search` via `erase`, with its query and signing budgets proved in `within`. The label $(\mu,523776w)$ is injective. The judge checks the norm, challenge encoding and equation. Theorem `checked` identifies the accepted oracle value at the digest and the **computed syndrome** of the submitted vector.
2. [FinalRead.lean](FinalRead.lean) reserves an expansion for the submitted seed and a final base read. `finalEq` accounts for the difference between the verifier's programmed view and the original reply. The challenge check uses the latter.
3. [CompileStrategy.lean](CompileStrategy.lean) handles all simulated attempts, exhaustion and adaptive queries. Each signing call reserves 512 expansions. Early success pads the unused slots with reads of the same cached seed. Such reads use no extra signing draws. Theorem `solverEq` proves pointwise equality with the earlier frozen target solver for every matrix, tape and pair of seed and expansion tables.
4. [TableBridge.lean](TableBridge.lean) proves `fullTables` by exchanging one fresh draw with a table entry and respecting previous assignments. [DirectOracle.lean](DirectOracle.lean) preserves the proposed witness in the plan. Theorem `directTables` relates its lazy score to the score against a complete independent oracle on all digest and syndrome pairs, including unused labels. Theorem `switchTables` combines both equalities with `seedToPolynomial`.
5. [DirectForgery.lean](DirectForgery.lean) averages the pointwise result and substitutes it into `numericalForgery`. Theorem `directForgery` leaves the original honest win count, MLWE advantage, digest-collision count and simulation cost in place. The new terms are the direct solver's success and the explicit seed loss. No ordinary Module-SIS hypothesis enters this route.

For the count normalization let $L$ count strategy, block and signing-tape combinations. Let $N_H,N_F,N_J$ be counts of complete tables and $V=N_J(MD)^Q D^f$. The seed target and digest scores have denominator $L N_H N_F$. The direct score has denominator $LV$. The honest count multiplied by $8380417^{1536}$ and the MLWE gap both have denominator $L N_H N_F 9^{2816}$. Dummy draws make these equalities valid after early termination. The proof never enumerates these spaces at cryptographic size.

[DirectBudget.lean](DirectBudget.lean) gives two sufficient conditions in namespace `LatticePost.Direct`. Here $f$ includes internal lookups. A cap of $q_F + 512q_S + 1$ covers $q_F$ outside expansions and the full signing and verification budget.

| Theorem | $Q,q_S$ each at most | $f$ at most | MLWE and digest each at most | Polynomial self-target at most | Forgery at most |
| --- | ---: | ---: | ---: | ---: | ---: |
| `smallProbability` | $2^{64}$ | $2^{74}$ | $2^{-131}$ | $2^{-129}$ | $2^{-128}$ |
| `halfSuccess` | $2^{128}$ | $2^{138}$ | $1/16$ | $1/4$ | $1/2$ |

[DirectChecks.lean](DirectChecks.lean) enumerates all table pairs in a small example attaining the loss, checks repeated reads under a nonidentity labeling, rejects an invalid witness, and tests an adaptive signing and submission strategy against the original solver. The separate arithmetic checks `parameterCheck` and `radiusLimit` concern one [external theorem's premise](../docs/security-budget.md#does-a-published-reduction-discharge-the-assumption).

The rightmost column depends on the preceding hypotheses. Lean proves the mathematical counts for the restricted classical model. The cost of implementing the clients and reductions, the computational advantage bounds, concrete SHAKE, byte encodings and quantum queries remain outside this result.

## Comparison with ordinary ML-DSA-65

The [comparison note](../docs/ordinary-comparison.md) states the assumptions and resource accounting. This route uses the ordinary public verifier as its endpoint. It does not need an independent SelfTargetMSIS estimate.

1. [RoundLift.lean](RoundLift.lean) proves that replacing the column of a uniform input by a conditional draw from its public rounding cell preserves the joint distribution. The endpoint cells have different widths.
2. [PublicReader.lean](PublicReader.lean) defines a verifier on an explicit frame and signature. Freezing the private signing tapes leaves an adaptive read tree. [PairTransfer.lean](PairTransfer.lean) proves the score identity even with retries, local hash overrides and failed requests. Dropping a submission whose digest was requested earlier leaves exactly the score already counted by the noncollision branch.
3. [KeyOnly.lean](KeyOnly.lean) constructs the reader from the rounded public key and independent coins. It makes at most the original number of outside hash reads. The independent verifier uses the original table. `uniformEq` identifies the uniform-input test with the earlier noncollision score after accounting for the lift draws.
4. [OrdinaryComparison.lean](OrdinaryComparison.lean) proves the bound with two MLWE gaps. [PairedTest.lean](PairedTest.lean) combines them using a fair coin. Divide `jointGap` by **twice** `denominator` for the distinguishing advantage. Divide the other counts by `denominator`. Theorem `half` gives a conditional constant-success comparison.
5. [NoSigning.lean](NoSigning.lean) proves exact transfer with zero signing calls for each fixed key and hash. It also checks rounding boundaries, a digest collision and unequal seeds with the same expansion. [ExpandedComparison.lean](ExpandedComparison.lean) gives a separate bound if the true unrounded column is supplied. The compressed-key theorem makes no such assumption.

## Limits of the SelfTargetMSIS assumption

The [parameter analysis](../docs/self-target.md) explains three results for the direct polynomial game.

- [TargetSupport.lean](TargetSupport.lean) bounds the mass of possible targets under the independent uniform distribution for each fixed public column.
- [CoverageCounts.lean](CoverageCounts.lean) proves a finite overlap inequality. [SyndromeCounts.lean](SyndromeCounts.lean) applies both rank proofs to the collision count for $Az+u$. [Coverage.lean](Coverage.lean) shows that fewer than $2^{-64}$ of uniform matrices are exceptional. [DenseWitnesses.lean](DenseWitnesses.lean) verifies more than $2^{18893}$ distinct admissible offers at every input and reply for each remaining matrix and every column. [QueryLimit.lean](QueryLimit.lean) shows why a bound on oracle calls alone fails, using a noncomputable choice of offers.
- [ChallengeRank.lean](ChallengeRank.lean) bounds the number of public columns that allow two replies to share a response. [ResponseLists.lean](ResponseLists.lean) takes the zero count `FewZeros` as a hypothesis for the exceptional-column estimate. [ResponseTrees.lean](ResponseTrees.lean) verifies the adaptive sum and averages over columns. The analysis explains the external number-theoretic step. The general game has no prior list requirement.

## Verification arithmetic

[Bounds.lean](Bounds.lean) proves the following individual claims.

- `shift196` bounds each signed negacyclic product coefficient by 196 given 49 terms and input coefficients of magnitude at most four.
- `shortError` gives the §7 coefficient bound 724481 for every Boolean hint. `verificationIdentity` checks the modular identity assuming the decomposition of the full relation, and `differenceBound` checks the §8 coefficient bound 1448962.

## Open work

Full correspondence to the implementation, runtime and concrete hardness remain open. The ideal seeded key theorem covers new verification points. The strong comparison adds the repeated-point case. The quantum forgery comparison uses a different route from the classical fork. The classical replay argument does not apply to quantum queries. Theorem 2 gives no bound on learning individual secret bits. These results establish no concrete security level.
