# Can we use LatticePost in production?

**No. Every profile is experimental.** This includes both builds of the integer reference. The [ML-DSA-44 experiment](ml-dsa-44.md) has a narrower proof scope. The numerical analysis below concerns the 33 ML-DSA-65 profiles from 160 through 1,440 bytes. The standard verifier accepting a recovered frame establishes correctness for that signature. It cannot tell how the signer selected its masks or what happened during failed attempts.

The immediate decision is to keep real signing keys out of the experiment. A faster computer changes how many trials fit in a day. It gives no assurance about private-key leakage.

[The comparison with published assumptions](assumption-coverage.md) identifies the extra lattice terms with standard problems at these parameters. The ordinary reader, Module-LWE decision algorithm and Module-SIS solver each need numerical bounds at their own costs. The private draws and coherent accesses must also fit those costs. NIST's security category alone supplies neither guarantee.

## What we can establish

The [strong comparison](strong-comparison.md) covers any new valid packet, including a second signature on a signed message. It gives a conditional bound in an ideal one-key experiment. The formulas below cover the first case of that proof, a new pair of frame and reconstructed commitment. **For the full strong game add the systematic Module-SIS success term.**

For one key and [33 profiles](wide-profiles.md), Lean verifies a [quantum forgery comparison](quantum-forgery.md) using a uniform expanded matrix, an independent ideal challenge table, fresh masks and classical signing attempts. With at most $2^{125}$ outside challenge reads including verification and $2^{104}$ trials, the bound is

$$
P_{\rm LP}\le P_{\rm ord}+2D+C+2^{-918}.
$$

The ordinary reader sees the rounded public key and makes zero signing requests. The other terms charge a Module-LWE decision advantage $D$, a digest collision event $C$ and the [signing replacement](quantum-simulation.md). The error bound applies only to that last change. None of the three computational terms has an established practical bound here.

Lean also checks an [ideal seeded extension](seeded-proof.md) with a 32-byte secret seed, a byte-valued root table and separate ideal matrix and short-vector tables. It charges $4k^2(2^{-256}+2^{-512})$ for at most $k$ coherent setup reads. With $k\le2^{60}$ and at most $2^{125}$ **combined** challenge and setup reads including verification, the verified bound is

$$
P_{\rm seeded}\le P_{\rm ordinary}+2D+C+2^{-133}.
$$

The [shared stream theorem](stream-interface.md) proves the same form of bound when a fatal setup or signing error ends the experiment without a win. Each mixed query costs two setup probes and one challenge read. The resulting cap is $2^{59}$ mixed queries per path. Lean also checks individual buffer tails and an adaptive bound on the first signing challenge overflow. The [wire-format proof](wire-proof.md) checks the dispatcher, packet round trips and recovery from successful attempts, and transfers this bound to queries on arbitrary byte strings. Concrete SHAKE, the provider and the C code still need separate justification.

Here $C$ is still explicit. The [broader paper argument](quantum-comparison.md) uses different query accounting and an independent numerical estimate for digest collisions.

For that paper argument, cap the number $T$ of signing trials at $2^{104}$ per key, outside challenge reads including verification at $2^{125}$, hidden setup queries at $2^{60}$ and digest calls below $2^{105}$. Write $P_{\rm ord}$ for ordinary key-only forgery success and $D$ for the specified decision advantage. With those additional assumptions the proposed bound including the collision charge is

$$
P_{\rm LP}\le P_{\rm ord}+2D+2^{-133}.
$$

This is an illustrative probability budget. In particular, it would suffice to show $P_{\rm ord},D\le 2^{-131}$ **at the cost of the constructed algorithms**. We have neither bound. The reader runs a copy of the adversary, simulates up to $T$ attempts, handles coherent lookups, and performs the ordinary verification. The reduction does not require an additional estimate for SelfTargetMSIS on this route. The [alternative analysis](security-budget.md) addresses that assumption separately.

The requester can adapt after seeing each generic result. A rejection does not mark a frame as signed. Even the strong comparison excludes quantum signing queries, other protocols using the same key and arbitrary leakage. The separate short-witness test addresses full key recovery. It cannot certify that every bit of the secret remains hidden.

## Can we avoid assuming ordinary forgery hardness?

Yes. The [direct quantum reduction](quantum-hardness.md) uses a different decision test and a seed-based SelfTargetMSIS term. For the same raw game with $2^{59}$ outside calls and $2^{104}$ trials, it suffices to bound target success by $2^{-129}$, the new decision gap by $2^{-130}$ and digest collision success by $2^{-131}$ to obtain a forgery probability at a new verification point of at most $2^{-128}$. Lean verifies the conditional statement. The computational bounds remain open. Counting hash queries alone cannot settle Module-LWE hardness, even with rounded public keys.

The [strong game](strong-comparison.md) also needs the matrix bound. Its three-term work threshold applies separately from these small-probability examples.

The [resource analysis](resource-bounds.md) specifies the work and storage the two assumptions must cover for each of two lookup methods. The [input-access bounds](input-queries.md) apply when each read reveals a single coefficient. Both reductions can afford to read the whole column. These bounds leave the production decision unchanged.

The [conditional work theorem](conditional-128.md) connects those budgets to a success threshold for a $2^{128}$ reservation. A second route keeps the real column and relies on ordinary key-only verification security with its low part disclosed. A [rounded-key version](rounded-bridge.md) places only the public key in the ordinary game and adds a Module-LWE test. The proof establishes the exact change in the reader's success rate in terms of the test advantage. The necessary numerical hardness bounds remain open. The example prices also require an independent implementation argument.

## What blocks deployment today?

| Question | Current evidence | Evidence needed to reconsider |
| --- | --- | --- |
| Does the proof cover the implementation? | The model uses ideal hash interfaces and exact arithmetic. The [C reference](../reference/README.md) uses integer arithmetic and concrete SHAKE. The [JavaScript driver](../ML-DSA-65-intervals.mjs) uses floating-point arrays and a specific Node key encoding. | A fixed protocol specification, reviewed integer implementation, independent test vectors and differential checks of the full signing and verification path. |
| Can failed attempts reveal private data? | The proof allows one generic rejection. The JavaScript driver branches early. The C reference uses full scans on normal attempts. Elapsed time, addresses, partial state and faults are outside the proof. | Define observable behavior, including cancellation and workers. Show that a trial hides its private checks under the chosen leakage model, with compiled-code review and independent side-channel and fault testing on target devices. |
| Will masks remain fresh? | Both request 5,300 bytes per attempt. Neither has an established bound on the joint distribution over a key's life. | Name the generator, entropy source, reseeding and failure behavior. Bound adversary advantage at actual output volume, including process cloning, restart and concurrent jobs. Review any change to mask derivation separately. |
| Are real keys protected? | The JavaScript driver exports a private seed. The C reference clears expanded key and trial allocations and exposes only a disposable signing handle. No complete lifetime or erasure argument is available. | Use an isolated signing boundary, purpose-specific keys, audited key handling and an explicit failure and retirement policy. Confirm intermediates never escape through diagnostics or retained state. |
| Is the claimed strength justified? | Neither a concrete 128-bit work bound nor a quantum security category follows from the reductions. The idealized comparison has residual computational assumptions. | Choose attack cost, success target, total query limits and key population. Account for simulation costs, concrete primitive assumptions and independent cryptographic review at those parameters. |
| Can a service promise completion? | One [413-byte trial series](../README.md#comparing-320-and-413-bytes) exhausted the 512-attempt limit once in 2,000 requests. The larger-profile estimates give no lower bound on success. | Establish realistic limits and availability for the intended workload. Test exhaustion, duplicate jobs, rollback and cancellation. Charge all workers to the key's attempt budget and return a distinct failure without releasing partial output. |

These are separate questions. A mathematical bound can hold even if a particular program violates its premises. Data-dependent control flow alone does not demonstrate successful key recovery.

## Why the random generator needs its own analysis

Even perfect arithmetic and successful verification would leave a gap. Fix a message and suppose an implementation derives a mask deterministically from a single uniform 256-bit seed with no other entropy. It can produce at most $2^{256}$ masks. The ideal source is uniform on $S^{1280}$ masks. Taking the generator's support as the distinguishing event gives statistical distance at least

$$
1-2^{256}/S^{1280}>1-2^{-14146}
$$

even at the smallest modeled width, $S=2439$. [Lean checks the size inequality](../proofs/QuantumBudget.lean). This example concerns the mask distribution. It neither describes the actual OS generator's state nor gives an efficient way to distinguish signatures.

A production argument can instead use computational pseudorandomness. For a proposed generator let $D_{\rm rng}$ bound distinguishing its output stream from ideal bytes in the same environment. An algorithm given either stream can run the whole signing experiment and score the event of interest. Thus one substitution costs at most $D_{\rm rng}$, provided the generator's other state and inputs are independent of the rest of the experiment or are modeled jointly. This simple step does not cover a secret-dependent derivation by itself. Any concrete hash substitution needs a separate justification.

| Workload with the current 5,300-byte draw | Cumulative pseudorandom output |
| --- | ---: |
| 512 attempts | 2,713,600 bytes |
| 31,504,589 attempts, the illustrative 800-byte 90th percentile | 167 GB |
| 9,081,156,850 attempts, the illustrative 873-byte 90th percentile | 48.1 TB |
| $2^{40}$ attempts | 5.83 PB |

Units are decimal. These are cumulative bytes generated, with no requirement to retain them or obtain that many bytes of fresh physical entropy. The two projected counts use the [30% postcheck estimate](wide-profiles.md#when-to-stop-trying). The existing driver does not perform these jobs.

## Integer implementation experiment

The [C reference](../reference/README.md) implements the complete signing and verified recovery path with disposable keys. Its [shared final checks](../reference/checks.h) take response coefficients, interval endpoints, residuals and adjustments. The routine uses full scans. It processes all 1,280 response and 1,536 residual positions. It scans all 55 hint slots for each of the 1,536 positions, avoiding an output index selected by the running hint count. It accumulates rejection flags, clears the entire suffix on any failure and returns one decision.

The [independent reference](../tests/fixed_checks.py) uses the exceptional rounding cell explicitly, a different packing method and early exits. It checks all 3,261 suffix bytes and the decision on 187 synthetic cases. These cover 33 widths, failure at different positions, strict guard endpoints, cyclic rounding and hint counts on both sides of 55. All passed on GCC 14.2 at `-O2`, also with the undefined-behavior sanitizer. The counters describe source-level work. An optimizer can transform the code. No machine-level timing claim follows.

The [differential test](../tests/reference.py) also checks 183 deterministic attempts covering all 33 profiles against a separate implementation using direct interpolation and large integer multiplication. This includes verified successes at 160, 320, 413 and 640 bytes. We also checked fresh-key recovery at those four sizes. Larger sizes have codec, arithmetic or exhaustion tests only. The provider generates keys internally, so the finite small-polynomial sampling model in the seeded appendix does not specify its implementation.

## Scope of standards and remaining implementation work

[FIPS 204](https://nvlpubs.nist.gov/nistpubs/fips/NIST.FIPS.204.pdf) specifies the standard signing algorithm in Algorithm 7. Sections 3.6.1–3.6.4 cover random generation, input checks, sensitive intermediates and floating-point arithmetic. LatticePost changes mask selection and rejection. Even after implementation hardening, applying the standard verifier to a frame would not make this signer a validated implementation of the standard algorithm.

Independent review must still evaluate the compiled private paths, leakage and fault behavior on target hardware, key lifetime, randomness and the correspondence between the algorithms and the cryptographic model. This repository ships no production signer.
