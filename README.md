# LatticePost

**A signature can carry a public message that an ordinary ML-DSA verifier authenticates.** LatticePost changes how the signer samples its mask. A decoder reads the payload from the signature and rebuilds the signed frame for the verifier. The recipient needs a trusted public key and an agreed profile. Sending the profile tag costs one extra byte.

> **Experimental.** Use disposable keys only. The payload is public. The modified signer has no established security level or FIPS conformance.

## ML-DSA-44 experiment

The [integer reference](reference/README.md#ml-dsa-44) generates a **2,420-byte signature**. Sending its tag takes the packet to **2,421 bytes**. The 413-byte demo uses a 425-byte profile with 12 zero bytes of application padding. OpenSSL checks the entire recovered frame before release.

[Can recovery require more than $2^{128}$ work to forge?](docs/ml-dsa-44.md) This remains open. The [conditional comparison](docs/comparison-44.md) now covers adaptive attempts and a fresh signature on an earlier frame. Its ordinary client has the expanded matrix and rounded public column. The inequality still charges two column tests, a digest event and a short-relation event in addition to ordinary verification.

[What happens on success?](docs/implementation-44.md) Lean checks a finite arithmetic attempt, recovery and separate ordinary verification for all 33 profiles. Lean also checks [completion bounds](docs/completion.md#what-the-profile-table-certifies) for a fixed payload, averaging over fresh expanded setups in both modes. The 425-byte mode 44 profile has a lower bound of 19.754% by 512 attempts, including ideal finite buffers. There is no per-key service guarantee.

## ML-DSA-65 experiment

The remainder of this page describes the original 3,309-byte format, its JavaScript demonstration and the ML-DSA-65 proof results.

**[What does the space saving cost?](docs/research.md)** With the tag, a 413-byte payload saves 412 bytes over sending the payload and a standard signature separately. In [one C reference study](docs/research.md#what-signing-costs), all 32 requests at 413 bytes finished within 512 attempts. Only 2 of 32 did at 640 bytes. All 256 requests across eight sizes eventually verified within the larger budget. The [largest payloads](docs/largest-profiles.md) have very small upper bounds on honest completion, even at the maximum attempt count.

**[What does Lean prove?](docs/wire-proof.md)** Across all 33 profiles, **if** the modeled signer succeeds, the correct tag recovers the original payload and the signature passes a [separate ordinary verifier](proofs/HonestVerification.lean). This does not guarantee a successful attempt.

**[How does security compare?](docs/strong-comparison.md)** We have a conditional reduction for one key with ideal hash functions. It counts any new valid packet, including a second signature on a signed message and a valid packet after a rejected request. With signing access, the bound depends on ordinary key-only forgery, Module-LWE, Module-SIS and explicit errors. [Matching the published problems](docs/assumption-coverage.md) leaves their concrete hardness and the cost of the simulations open. We cannot infer 128-bit security or parity with ML-DSA-65. See the [production assessment](docs/production.md).

## Honest signing and recovery

In both modes, the [expanded-key proofs](docs/expanded-keys.md) connect
successful initialization and a released signature to the supplied public
key. The [mode 44](docs/implementation-44.md) and [mode 65](docs/implementation-65.md)
models recover the payload and verify its frame using the same hash
source. The [request loop](docs/signer-accounting.md) distinguishes
ordinary retries, fatal errors and exhausted budgets.

[Completion estimates](docs/completion.md) include [finite sampling](docs/finite-shortages.md)
and [upper bounds by payload and cap](docs/completion-ceilings.md)
in an ideal experiment. Actual provider and compiler behavior remain
outside the proof. See the [proof guide](proofs/README.md#honest-signing-and-recovery),
[checks against C](docs/source-correspondence.md) and
[reproduction commands](docs/defensive-recovery.md).

The [C verification suite](verification/README.md) checks selected contracts
for every reachable reference function in both modes. The
[recovery proof](verification/recovery.md) connects the extracted C wrapper
to the Lean packet and verification specifications, conditional on provider
agreement. The [candidate proof](verification/candidates.md) covers recovery
before publication, including the case where verification fails after retries.
The [field writer proof](verification/writer.md) covers shared bits,
readback and ordered byte accesses in both modes. The
[hint proof](verification/hints.md) connects the extracted finishing loops
to the complete serialized suffix and rejection clearing.
The [polynomial proof](verification/polynomials.md) connects the modeled
in-place transforms and matrix products to those bytes, starting with a
payload, a random byte buffer and expanded inputs. It also checks the
ordered transform accesses. The [key and signing proof](verification/keys.md)
starts from the expanded key bytes, derives the stored arrays and
identifies which charged draw produced each released signature. It also
covers modeled failures during signing and recovery. The
[ownership proof](verification/lifetime.md) checks constructor exits,
workspace cleanup between retries and disposal after sequential calls.
The [memory proof](verification/memory.md) connects WP's typed cells to
Lean buffers and checks how the signer reuses its workspace for recovery.
The [refinement proof](verification/refinement.md) follows intermediate
buffer states through recovery, both field writers and the signature
suffix, including rejected candidates.
The [trace proof](verification/flow.md) states which public inputs and released
decisions must agree. Hardware constant time and full C-to-Lean equivalence
remain open.

## Integer reference

The [C11 reference](reference/README.md) implements all 33 experimental profiles with integer arithmetic, fixed scans of private coefficients, explicit attempt budgets and independent public-key verification before release. It generates disposable keys with OpenSSL. Run `sh reference/check.sh` for the demo and differential tests. The optional [640-byte demo](reference/README.md#run) uses a fresh key. The largest profiles remain impractical to sign.

## Run the experiment

Use Node.js 24.24.0 with ML-DSA support. The prototype expects the seed-only PKCS#8 layout tested with OpenSSL 3.5.10. No npm dependencies are required.

```sh
node ML-DSA-65-intervals.mjs
```

By default, the [standalone program](ML-DSA-65-intervals.mjs) generates five keys in memory and runs 200 cases per profile. It verifies every signature with Node's independent verifier. This run compares the full-range control and the original 160- and 320-byte profiles. For each successful recovery it checks the exact message and rejects altered signatures, a changed message, wrong profiles and a wrong key. A request that reaches 512 attempts without a signature is reported as exhausted. The driver never retries an exhausted request.

Use `node ML-DSA-65-intervals.mjs --413` to include the experimental 413-byte profile. Use `--codec` for encoding checks only, or `--study` for 2,000 requests per profile at 320 and 413 bytes on the same 20 disposable keys. The longer study can take several minutes.

## How it works

ML-DSA signs using a response `z = y + c·s₁`. The signer chooses a mask `y`, derives a challenge `c` from the message and commitment, then adds a small secret-dependent displacement. LatticePost chooses where the response should land before drawing the mask.

| Profile | Symbol choices | Recovered bytes | Allowed response intervals |
| --- | ---: | ---: | --- |
| 0, full-range control | — | 0 | −524091 through 524091 |
| 1 | 2 | 160 | [−524091, −1], [1, 524091] |
| 2 | 4 | 320 | [−524090, −262046], [−262045, −1], [1, 262045], [262046, 524090] |
| 6, opt-in | 6 | 413 | Six intervals of 174697 integers each, from −524091 to 524091 excluding zero |

1. **Frame the message.** Sign the domain label `Test only / ML-DSA-65 recovery / v1`, a zero byte, one profile byte and the fixed-length payload. The ML-DSA context is empty.
2. **Assign intervals.** Read the payload as a little-endian integer and take the least significant digit first in base 2, 4 or 6. Each of 1,280 coefficients carries one symbol. The table lists intervals in ascending symbol order. For example, in profile 1 a negative response means zero and a positive response means one.
3. **Sample and sign.** Expand each selected interval by 196 on both ends, the maximum displacement in this parameter set. Draw each mask coefficient uniformly from its expanded interval. Retry with a fresh mask if any response misses its target or another signing check fails. The prototype caps signing at 512 attempts.
4. **Recover and authenticate.** Decode each response interval, reconstruct the framed message and verify the original signature. Reject invalid encodings and failed verification. Treat decoded bytes as untrusted until verification succeeds.

Profile 6 gains 93 bytes over profile 2. The 1,280 base-six digits encode 413 whole bytes. The decoder rejects integers at or above $256^{413}$, preserving a unique encoding for every accepted payload. No message search or separate offset is needed. The tradeoff is more signing attempts. The signature size excludes key identifiers, framing for transport and any external metadata.

## Prior work

[Galteland and Gjøsteen (2019), §2.2.2](https://eprint.iacr.org/2019/574.pdf#page=4) put auxiliary symbols in the high digits of a Dilithium mask. They restrict the remaining randomness to keep a shift from changing the symbol. Here the embedded bytes are the signed payload itself. We draw from a wider range and reject responses outside the selected interval.

[Compare the two rules on one coefficient](docs/research.md#what-widening-the-mask-interval-buys) and see how ordinary ML-DSA and FALCON-MRM handle the message. Prior lattice message-recovery schemes exist. We make no priority claim.

## Can we fit a larger payload?

The [analysis of larger payloads and longer runs](docs/wide-profiles.md) extends the classical simulation, key-recovery and forgery reductions in Lean to 33 profiles with a shared attempt budget. The caller can see generic rejections and switch sizes. This includes 640–873 bytes and a 1,440-byte stress case. Even with $2^{40}$ attempts, the latter has success probability below $2^{-283}$ under the stated model and query limits. The C reference implements the full range. Its codec tests cover every size. The JavaScript driver still has the three sizes above.

The [rejection analysis](docs/rejection-limit.md) proves a limit for this proof strategy. If every bounded shift must give the same accepted distribution and pass rate, our sampler already maximizes the chance of passing the interval check. At 1,440 bytes that chance falls below $2^{-323}$ per attempt. A separate analysis considers the shifts produced by a random expanded secret and allows some statistical error. For a family of centered nonuniform targets, the same note derives a separate bound under explicit assumptions. Other designs remain open.

## Security and evidence

**Unconditional hardness remains open.** The [hardness investigation](docs/hardness-findings.md) gives a precise work statement, a Lean counterexample to one proposed proof strategy, and a reproducible audit of small proof certificates. The comparison uses a deliberately modified verifier. It gives no forgery against LatticePost or unconditional 128-bit guarantee.

The [original security analysis](docs/security-proof.md) gives conditional bounds for recovering the signing vector and forging a signature on a fresh message. It excludes every requested frame from the freshness test, including failed requests. The observer sees retry counts and failures. The proof models the challenge hash as a programmable random oracle. Its quantum-query extension and its specific two-stage challenge assumption need independent review.

The [strong comparison](docs/strong-comparison.md) records only issued packets and includes two cases. A new pair of framed message and reconstructed commitment is covered by the quantum results below. A different signature for an already issued pair adds a [uniform Module-SIS term](proofs/StrongPlayer.lean). The thresholds for the first case alone do not bound both cases.

The earlier [comparison with ordinary ML-DSA-65](docs/ordinary-comparison.md) is one-way. With an expanded key and no signing requests, a LatticePost forgery transfers exactly to the ordinary verifier on the recovered frame. With adaptive requests, Lean bounds [quantum](proofs/QuantumComparison.lean) and classical forgery success by ordinary key-only forgery success plus a Module-LWE term, digest collisions and a simulation error. This is a mathematical model with ideal challenge hashing. Equal practical security remains open.

The [direct quantum reduction](docs/quantum-hardness.md) replaces the ordinary forgery premise with a seed-based SelfTargetMSIS problem and uses one different Module-LWE test. Lean proves that, under the stated query and collision limits, a 50% success rate on new verification points implies at least $7/32$ target success or $7/32$ decision advantage. [The rounded-key count](proofs/PublicSupport.lean) explains why the proof still needs a limit on computation between queries.

The [hypotheses for the work bound](docs/conditional-128.md) give sufficient conditions to rule out a 50% forgery rate on new verification points under an explicit work reservation. One route uses the two lattice assumptions. A second uses ordinary forgery security with the genuine low column supplied. [The rounded-key reduction](docs/rounded-bridge.md) removes that extra input from the ordinary game and accounts for the change with a Module-LWE test. With zero signing attempts only a key-setup error remains. The adaptive work bounds require justified implementation costs and an ideal digest estimate. **The required hardness bounds remain open.**

The [resource analysis](docs/resource-bounds.md) prices both clients and their private history. At the $7/32$ threshold, the [input-access argument](docs/input-queries.md) requires at least 43 quantum coefficient reads for the decision task and 1,104 for the seed target when the unknown column is available only through those reads. With separate output wires, [Lean also proves](proofs/GateCone.lean) a lower bound of 26,700 deterministic two-wire gates for the seed target. The entire column fits in 1,536 reads. The work needed after loading it remains open.

The [classical security assessment](docs/security-budget.md) checks what the classical bounds would require. Lean verifies a [direct classical reduction](proofs/README.md#direct-classical-forgery-bound) that avoids replay when both ideal functions are accessible only by queries. It requires a computational bound for polynomial SelfTargetMSIS. The [independent SelfTargetMSIS analysis](docs/self-target.md) shows why counting queries alone cannot give that bound. It limits success when possible response vectors are listed before each reply. The general solver can compute a response after seeing the reply. The available results do not establish 128-bit security.

The [seeded-model appendix](docs/seeded-model.md) examines key generation and finite random buffers under additional idealizations. Neither document establishes a security level for the JavaScript implementation. The [earlier assessment](docs/ML-DSA-interval-security.pdf) records the original statistics and open questions.

Lean verifies [quantum signing simulation](proofs/QuantumCertificate.lean), [classical simulation](proofs/README.md#adaptive-classical-simulation), the [key-recovery reduction](proofs/README.md#classical-key-recovery) and the [fresh-message forgery reduction](proofs/README.md#classical-fresh-message-forgery) for uniform expanded matrices and an ideal challenge oracle. The [classical forking proof](proofs/README.md#classical-forking) lets us replace the seed-based self-target term with a bound involving systematic Module-SIS and challenge collisions. The [tighter bound](proofs/README.md#tighter-classical-bound) charges a collision only at the winning input. Both routes still depend on Module-LWE and digest collisions. The proof guide lists the model assumptions and open steps. To run them with Lean 4.22.0, use the following command from the repository root.

```sh
sh proofs/check.sh
```

Run `sh proofs/check.sh --wire` to also compare the executable Lean encoders with the C reference and Python. The tests include four public fixtures verified by OpenSSL. See [dependencies and coverage](docs/wire-proof.md#reproduce-the-checks).

Run the exact arithmetic checks and the exhaustive small example with Python 3.11 or newer. These tests check individual claims, leaving the full argument for mathematical review.

```sh
python tests/proof_checks.py
python tests/rejection_limit.py
python tests/retries.py
python tests/wide_profiles.py
python tests/quantum_budget.py
python tests/quantum_forgery.py
python tests/strong_comparison.py
python tests/baseline.py
python tests/quantum_target.py
python tests/seeded_setup.py
python tests/stream_interface.py
```

The optional [synthetic harness](tests/fixed_checks.c) calls the same [integer checks](reference/checks.h) as the C signer and never loads a key. Run `python tests/fixed_checks.py` on Linux with a C11 compiler. With GCC and the undefined-behavior sanitizer available, also run `LP_UBSAN=1 python tests/fixed_checks.py`. These tests check the fixed traversal of the final checks. They cannot certify machine-level timing or the signer.

### Comparing 320 and 413 bytes

One `--study` run used 20 fresh keys, four fixed patterns per key and 1,920 random payloads per profile. Both profiles use the full 196-unit margin. Every returned signature was 3,309 bytes, recovered exactly and passed independent verification. All 23,994 negative checks passed.

| Payload | Verified / requested | Exhausted | Mean attempts | 95th percentile |
| --- | ---: | ---: | ---: | ---: |
| 320 bytes | 2,000 / 2,000 | 0 | 22.3255 | 65 |
| 413 bytes | 1,999 / 2,000 | 1 | 56.681 | 166 |

These are observations from one run. Counts include exhausted requests. The 29% capacity gain cost about 2.54 times as many signing attempts. Reliability on arbitrary keys and messages remains unknown. The original leakage studies below cover the earlier profiles only.

### Original recorded experiments

| Profile | Recorded signatures | Mean attempts |
| --- | ---: | ---: |
| Control | 3,072 | 5.18 |
| 160 bytes | 28,672 | 8.32 |
| 320 bytes | 118,784 | 21.63 |

The study used 136 disposable keys. Initial statistical anomalies did not repeat on fresh keys. These tests cannot rule out key leakage or prove resistance to forgery. The JavaScript signer uses variable-time branches, floating-point arithmetic and direct random sampling without the standard hedged derivation. Device side channels remain untested.

The [evidence guide](tests/evidence/README.md) documents the original harnesses, study plans, aggregate measurements and reproduction steps. The harnesses preserve the source used in the study. Run the following from the project root to check the recorded results with Python 3.12, NumPy and SciPy.

```sh
cd tests/evidence
sha256sum -c SHA256SUMS
python math_checks.py
python results.py
python persistence.py
python recheck.py
python counts.py
```

See [NIST FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) for the underlying standard and the report for further references.

## License

[MIT](LICENSE). The research warning describes the limits of the evidence. It imposes no additional license restrictions.
