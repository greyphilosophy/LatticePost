# Integer reference signer

**Research only.** This C11 implementation signs and recovers fixed-size public messages with disposable keys. A standard ML-DSA-65 verifier checks the signed frame. The mask distribution and additional rejection checks are experimental. No security level, production readiness, constant-time behavior or FIPS conformance has been established.

## Run

From the repository root, use a C compiler and OpenSSL with ML-DSA-65 support. Tested on Linux with GCC 14.2 and OpenSSL 3.5.10. The provider must support raw expanded private keys and raw public keys. The demo uses an in-memory test pattern and destroys its key before recovery.

```sh
cc -O2 -std=c11 -Wall -Wextra -Werror -Wpedantic \
  reference/latticepost.c reference/demo.c -lcrypto -o /tmp/latticepost-demo
/tmp/latticepost-demo
/tmp/latticepost-demo --640
```

The default is 413 bytes with at most 4,096 attempts. The optional 640-byte experiment allows 131,072 attempts and may take longer. Exit code 2 means the budget ran out. These are demo limits. The [JavaScript experiment](../ML-DSA-65-intervals.mjs) retains its own 512-attempt cap.

## Interface and format

The [header](latticepost.h) defines the interface. Only a return value equal to `LP_OK` counts as success. Errors may be negative. Use the exact buffer lengths, provide separate buffers and check the result before reading output.

1. `lp_bytes(tag)` returns the exact payload size, or zero for an unknown tag. This reference uses the [33 experimental assignments](../docs/wide-profiles.md#what-the-recipient-checks). Tags 1, 2, 6, 16 and 255 encode 160, 320, 413, 640 and 1,440 bytes respectively. The last one is a stress case with negligible signing probability.
2. `lp_new` generates one dedicated key with a finite lifetime budget. It outputs a raw 1,952-byte public key. The opaque signer has no secret import or export API. Never share it across threads, copy it, fork a running signer or restore it from a snapshot. The counter lives in memory.
3. `lp_sign` charges every started attempt to the key, also enforcing a separate per-call cap. It returns `LP_EXHAUSTED` if either budget runs out. Internal failures return `LP_ERROR` and retire the handle. Invalid arguments return `LP_INVALID`. Always release the handle with `lp_free`.
4. `lp_recover` requires the exact tag, a **trusted** raw public key and the 3,309-byte signature. It rejects malformed lengths, interval gaps and integer overflow. It releases bytes only after OpenSSL verifies the recovered frame under that public key. An attacker-supplied key cannot establish identity.

The signed bytes are the ASCII string `Test only / ML-DSA-65 recovery / v1`, one NUL byte, one tag byte and the entire fixed-length payload. The ML-DSA context is empty. The signature carries neither a separate tag nor a key identifier. The payload is readable by anyone. Use a distinct key for this experiment.

## What the hardening covers

- **Key setup.** OpenSSL generates the key. The reference requires a 4,032-byte expanded secret. It checks the public seed, public-key hash, small-coefficient ranges, public high digits and private low digits against the matrix relation. Only public matrix expansion uses variable-length coefficient selection. Provider internals have their own behavior.
- **Exact arithmetic.** The transforms use canonical residues in 32-bit words and products below $2^{46}$ in 64-bit words. Reduction uses the fixed public modulus. The payload codec uses bytewise long division and multiply-add. Radix 512 digits fit in the working integers. The codec may use public-data-dependent operations.
- **Fresh masks.** Each attempt requests 5,300 bytes through `RAND_priv_bytes`. Each 32-bit word below the largest multiple of the source width at most $2^{32}$ is eligible. A public reciprocal and one correction give its residue. The first 1,280 eligible words are used. For input index $i$, a successful buffer permits at most 45 earlier skips. The loop scans all in-range indices $i-j$ for $0\le j\le45$, selecting by mask. If there are more than 45 skips in total the buffer fails.
- **Private paths.** The challenge consumes a 256-byte SHAKE buffer. All 248 index bytes are processed, even after 49 successful placements. Two full scans per byte replace the indexed read and assignments. A normal trial evaluates every polynomial product, response and residual and scans all 55 hint slots at every residual. It accumulates one rejection result. Short mask or challenge buffers are fatal.
- **Release and disposal.** On candidate acceptance, the signer runs public-key recovery and compares the full payload before copying a signature out. Failed trials clear the working arrays. Large secret allocations use OpenSSL clearing functions. This cannot guarantee erasure of registers, compiler temporaries, provider state, swap or crash dumps.

The source aims to avoid secret-dependent branches and addresses **within normal attempts**. Message, profile, total trial count, success and exhaustion are public. Provider failures can terminate early. Compilation, instruction latency, caches, physical leakage and faults still need independent assessment. No meaningful timing guarantee follows from equal loop counts. Real randomness and SHAKE also require assumptions beyond the [proof model](../docs/production.md).

## Check the implementation

With Python 3.11 or later and the build dependencies above, run the following on Linux.

```sh
sh reference/check.sh
LP_SANITIZE=1 LP_UBSAN=1 sh reference/check.sh
```

- [C tests](../tests/reference.c) check codecs, cutoff arithmetic, rejection positions, challenge expansion, transform inversion, private key consistency, caps, changed signatures, wrong keys and failed randomness. One test deliberately corrupts the public key used by the signer to exercise the release check. Only the test build substitutes the random provider.
- The test-only fixture derives its key from the **public** 32 bytes 0 through 31. Deterministic mask blocks use SHAKE256 over the tag and a four-byte little-endian index. The `vectors` trace contains checksums only. The separate `packets` test mode supplies four verified, tagged signatures from the same public fixture to the [Lean recovery test](../docs/wire-proof.md#reproduce-the-checks). The fixture covers 183 trials, including a preselected successful 640-byte case at index 2081. It is a correctness test and gives no estimate of success rates.
- [Python](../tests/reference.py) independently derives the fixture key, interpolates the public matrix directly and performs polynomial multiplication using large integers with 64-bit coefficient spacing. It compares checksums covering public key, digest, commitment, endpoints, offsets, responses, products, rejection decision and packed bytes. All 33 profiles have at least one trace. Successful signatures in the fixtures span 160, 320, 413 and 640 bytes. The deterministic key path is absent from the signer.
- [Synthetic tests](../tests/fixed_checks.py) exercise 187 boundary cases against the same [final checks](checks.h) used by the signer.

The sanitizers require compatible tools and runtime permissions. In a traced environment where LeakSanitizer cannot run, setting `ASAN_OPTIONS=detect_leaks=0` retains address and undefined-behavior checks and leaves leaks untested. No sanitizer result establishes timing safety.
