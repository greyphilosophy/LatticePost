# Public message recovery with an ML-DSA-65 verifier

**Experimental result.** A modified signer can put a public payload in the response coefficients of a 3,309-byte signature. The recipient needs a trusted key and a one-byte profile tag, which can be agreed in advance. The decoder reconstructs the signed frame. An ordinary ML-DSA-65 verifier then checks that frame and the signature. The cost of carrying more bytes falls mainly on the signer.

## What changes relative to earlier work?

| Design | What the recipient needs | Where the message goes |
| --- | --- | --- |
| [ML-DSA-65, FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) | Public key, signature and message | The verifier takes the message as input. Sending 413 bytes separately with the signature takes 3,722 bytes before metadata. |
| [Galteland and Gjøsteen, §2.2.2](https://eprint.iacr.org/2019/574.pdf#page=4) | The public response reveals auxiliary symbols. Ordinary verification still uses the signed message. | High decimal digits of a Dilithium mask carry extra data. Restricting the remaining digits protects the symbol against the response shift. |
| [FALCON-MRM](https://eprint.iacr.org/2026/420) | A verifier implementing FALCON's message recovery mode | The mode changes hashing and parsing to recover message bytes. It uses a different signature system. |
| LatticePost | Public key, profile, decoder and ordinary ML-DSA-65 verifier | The payload itself selects the response intervals. The frame authenticates the label, tag and payload. At 413 bytes the packet takes 3,310 bytes with the tag, saving 412 bytes before metadata. |

[Tian and Huang (2013)](https://doi.org/10.1504/IJESDF.2013.058658) already describe two lattice message-recovery schemes in their abstract. The available abstract leaves the detailed sampling rules unresolved. We make no priority claim for the construction or the rejection rule.

### What widening the mask interval buys

Consider a symbol recovered from any integer 1 through 5. Draw a uniform mask and add a fixed shift of at most one. This example isolates the interval check, with simplified numbers for both rules.

| Mask range | Outputs kept for shift −1 | Outputs kept for shift +1 | Pass rate |
| --- | --- | --- | --- |
| Interior, 2 through 4 | 1, 2, 3 | 3, 4, 5 | 3/3 |
| Expanded, 0 through 6 | 1, 2, 3, 4, 5 | 1, 2, 3, 4, 5 | 5/7 |

Both rules preserve the symbol. The expanded range gives every target value probability 1/7 for either shift. Two of the seven possible masks lead to rejection for each fixed shift. [The exact check](../tests/rejection_limit.py) includes the zero shift and counts those rejections.

The real shift depends on a challenge derived from the mask's commitment. Averaging over fixed shifts would lose that dependence. The [signing simulation](quantum-simulation.md) accounts for the hash queries and for what the caller learns from each rejected attempt. The example alone gives no security guarantee for either design.

## What signing costs

One run used 32 disposable C reference keys. For each key we signed one fresh random payload at each size in the order shown, allowing 131,072 attempts per request. The last two columns count verified, byte-exact recoveries by each cutoff in the **same** run. The 512-attempt column illustrates a smaller budget. The JavaScript driver supports only the first three sizes.

| Payload bytes | Median attempts | Mean attempts | Maximum | By 512 | By 131,072 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 160 | 4.5 | 8.91 | 32 | 32/32 | 32/32 |
| 320 | 13 | 15.19 | 54 | 32/32 | 32/32 |
| 413 | 31.5 | 52.75 | 215 | 32/32 | 32/32 |
| 480 | 77.5 | 135.03 | 557 | 31/32 | 32/32 |
| 531 | 342.5 | 456.59 | 1,722 | 21/32 | 32/32 |
| 573 | 569.5 | 799.12 | 3,068 | 13/32 | 32/32 |
| 609 | 1,983 | 3,204.84 | 11,886 | 4/32 | 32/32 |
| 640 | 4,771.5 | 6,855.19 | 22,644 | 2/32 | 32/32 |

At 413 bytes all 32 requests finished within 512 attempts. At 640 bytes only two did. The counts include the successful attempt. No request exhausted the larger budget. This small run measures retries. It gives no guarantee for other keys, messages or devices.

**Why stop at 640 here?** All 33 profiles have a decoder. At 1,440 bytes the independent-challenge interval check alone passes with probability $(2047/2439)^{1280}$, about $4\times10^{-98}$ per draw. In the [expanded classical model](wide-profiles.md#when-to-stop-trying), a designated job with $2^{40}$ attempts succeeds with probability below $2^{-283}$, averaged over setup with at most $2^{64}$ outside challenge queries including final verification and $2^{104}$ total attempts. This is a bound for this sampler under those assumptions. Other designs may behave differently.

## What the proofs establish

- **Completion.** Fix the payload before setup. For one ideal attempt, the [lower bound](completion.md) is $0.286g$ in mode 44 and $0.256g$ in mode 65, where $g$ is the interval pass probability. Lean checks [both endpoints](completion.md#what-the-profile-table-certifies) for finite signing buffers on all profiles at three retry caps. The lower bounds average over expanded setups with one key and shared tables per job.

- **Correctness on success.** [The codec](wire-proof.md) recovers the intended bytes. [Two separate Lean results](../proofs/HonestVerification.lean) use the modeled commitment hash to establish packet acceptance and ordinary verification. These results give no guarantee that the signer will finish within a chosen budget.
- **What counts as a forgery.** The [original classical game](security-proof.md#1-model-and-security-games) excludes every requested frame, even after failure. The [strong comparison](strong-comparison.md#what-counts-as-a-win) excludes only exact replays of issued packets among valid submissions. A generic rejection consumes an attempt and leaves the frame eligible. A second valid signature on a signed frame also counts. A fatal error ends this game without a win.
- **Conditional security reduction.** For one key across the 33 profiles, the strong game permits quantum queries to ideal byte streams and adaptive classical signing attempts. With [no signing attempts](strong-comparison.md#the-comparison), the reduction to ordinary verification adds only a setup error. With signing access, [the comparison](assumption-coverage.md) bounds forgery success by ordinary key-only forgery success, twice a Module-LWE distinguishing advantage, a Module-SIS success probability and explicit errors. A bound on ordinary ML-DSA alone leaves two terms unresolved.

The [Lean checks](../proofs/README.md) verify implications. Listing the foundational axioms used by Lean does not discharge hypotheses passed to a theorem. In particular, the numerical example with a $2^{128}$ work reservation assumes an ideal digest estimate. Applying a hardness bound at that price also requires a model that pays for the reductions' private random functions, memory and coherent access. Neither those costs nor the required hardness bounds have been established. The [input-read bounds](input-queries.md) leave the cost of computation after reading all 1,536 public coefficients open.

**No security level or equivalence to ML-DSA-65 is established.** The [implementation assessment](production.md) leaves concrete SHAKE, randomness, equivalence of the C signer to the model, timing and leakage open. Keep production keys separate. Independent review of the sampling comparison, the oracle model and the implementation remains necessary.

## Reproduce the retry study

[Recorded counts](../tests/retries.csv) contain only sample indices, public profiles, lengths, attempts and verification outcomes. Run the following from the repository root with Python 3.11 or later and the [reference prerequisites](../reference/README.md#run). The recorded run used GCC 14.2 and OpenSSL 3.5.10. A fresh run should give different counts.

```sh
python3 tests/retries.py tests/retries.csv
python3 tests/rejection_limit.py
cc -O2 -std=c11 -Wall -Wextra -Werror -Wpedantic tests/retries.c -lcrypto -o /tmp/lp-retries
/tmp/lp-retries > /tmp/lp-retries.csv && python3 tests/retries.py /tmp/lp-retries.csv
```

[The harness](../tests/retries.c) reads the reference signer's remaining budget before and after each call. Any internal error or recovery mismatch stops the run. [The summary check](../tests/retries.py) rejects incomplete samples and duplicate observations and checks the published table against the recorded counts.
