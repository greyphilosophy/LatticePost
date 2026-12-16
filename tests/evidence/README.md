# Repeated signatures in the ML-DSA-65 interval experiment

These files accompany ML-DSA-interval-security.pdf. They describe an experimental mask distribution and a limited set of leakage diagnostics. They do not provide a validated signing implementation or a security certification. No production keys, signature samples, mask samples, per-position measurements or document data are included. Use only the self-contained tests with disposable keys.

## Check the recorded results

Extract the archive into an empty folder and use that folder as the working directory. The runs used Python 3.12.16 with NumPy 2.3.5 and SciPy 1.17.0. The checks run without network access when dependencies are available.

```sh
sha256sum -c SHA256SUMS
python math_checks.py
python results.py
python persistence.py
python recheck.py
python counts.py
```

The SHA-256 manifest checks the original archive contents before running the scripts. The last four scripts regenerate the CSVs from the supplied aggregate JSON data. Library and platform differences may affect the last decimal places. The plan files record which outcomes were selected before the corresponding fresh runs.

- math_checks.py checks all modular residues at both extreme displacements. It checks interval containment at every possible integer displacement and evaluates the numerical bounds in the report.
- results.py uses set-1.json through set-96.json. Each JSON file comes from a separate key. The summary table counts unique signatures per mode. Exploration rows overlap. Confirmation uses only keys 33 through 96 and the three comparisons in replication-plan.txt.
- persistence.py uses persistence-1.json through persistence-8.json from eight additional keys. These observations are separate from the first 96. The two score rows for each mode describe the same signatures. Count each signature only once.
- recheck.py reads recheck-1.json through recheck-32.json. These are 32 additional keys, with only the preselected 320-byte center product used for inference.
- counts.py counts each successful signature once across the three studies. It reports totals and loop counts for page 1. The key sets overlap across modes.

## Read the measurements

Mode 0 is a direct full-range mask control. Modes 1 and 2 embed 160 and 320 bytes. Each mode has 1,280 response coefficients. Signing checks include independent verification through Node and, in the two experimental profiles, exact message recovery. Each process checks for repeated SHAKE256 fingerprints of accepted encoded commitments within its own key. A failed assertion stops the run.

In the set files each row covers 128 signatures in a single input group. The groups use zero bytes, bytes set to 255, or a chain from a fixed first message with subsequent messages derived by hashing the preceding signature. The center and edge fields sum the per-signature means of the signed scores defined on page 3. The CSVs divide by the signature count per key and scale center by 1,000 and edge by 1,000,000. The intervals use the sample standard error across independent key means. The exploratory tests are unadjusted and were inspected before selecting the confirmation tests.

The persistence and recheck files use identical zero-filled messages. Each row covers 2,048 signatures. The center and edge fields store the mean across positions of products of the two half-sample means, in unscaled units. The CSV scale column gives the multiplier applied to those products. This diagnostic has few independent keys and is descriptive.

Across all studies, hits counts coefficients in one of the two 16-position boundary strips. Trials counts total signing attempts and maxTrials gives the largest number needed for a single signature. No wall-clock, power or memory-access measurements were made. An interval for a diagnostic is not a bound on an attacker's success probability.

## Run fresh disposable-key checks

The harnesses were tested on Node 24.24.0 with OpenSSL 3.5.10 and require the same seed-only ML-DSA-65 PKCS#8 layout. They generate a new key and synthetic data in memory on every invocation. No external input is accepted. The inherited header in the first three scripts refers to the original demonstration file. Each script below runs independently and prints only JSON aggregates.

```sh
node check.mjs
node confirm.mjs
node repeat.mjs
node persistence.mjs
node recheck.mjs
```

To generate a new study, work in a separate folder. Copy the scripts and save one invocation's standard output per file using the following ranges.

| Harness | Files | Profiles |
| --- | --- | --- |
| check.mjs | set-1.json through set-8.json | Control and both recovery modes |
| confirm.mjs | set-9.json through set-32.json | Both recovery modes |
| repeat.mjs | set-33.json through set-96.json | 320 bytes only |
| persistence.mjs | persistence-1.json through persistence-8.json | Both recovery modes |
| recheck.mjs | recheck-1.json through recheck-32.json | 320 bytes only |

Run the four CSV generation scripts in that folder. Fresh outputs will differ. No test invokes a message search. All harnesses use the signing logic of ML-DSA-65-intervals.mjs with additional in-memory checks, diagnostic accumulators and a different test driver. The SHA-256 of that original file was 715d3378da0255bacd101b2306ae52e5885f887a797aaf382e92517c3dcd5c62.
