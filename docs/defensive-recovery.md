# Defensive checks for honest LatticePost recovery

These checks focus on functional correctness of the research reference. They
use only public synthetic messages and fresh disposable keys. They make no
claim about security strength, key exposure, constant-time execution, whole-program
or compiler verification, or the probability that any given key will finish.

## Saved conformance runs

Both runs used two fresh disposable keys per mode and 64 requests per
key. The files contain only public workload labels and cumulative
attempt buckets. Keys, signatures and message contents are excluded.
The two runs have separate session numbers. A session with the same
number in both runs uses different keys.

| Run | Mode | Requests | By 1 | By 32 | By 512 | By 4,096 | By 131,072 | Exhausted |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Checkpoint](../tests/recovery/checkpoint.csv) | 44 | 128 | 1 | 33 | 78 | 117 | 128 | 0 |
| [Checkpoint](../tests/recovery/checkpoint.csv) | 65 | 128 | 2 | 40 | 91 | 114 | 128 | 0 |
| [Recheck](../tests/recovery/recheck.csv) | 44 | 128 | 3 | 36 | 80 | 104 | 128 | 0 |
| [Recheck](../tests/recovery/recheck.csv) | 65 | 128 | 4 | 43 | 91 | 116 | 128 | 0 |

The checkpoint rows were saved with the earlier test harness. The
recheck used a new run of that harness. Each successful request passed
both byte comparison and separate OpenSSL verification. These counts
describe the particular mixed workloads below. The [completion bounds](completion.md)
use a different experiment with one fixed payload per sampled setup.
The original longer study lost its per-request rows and is excluded.

Run `sh tests/check_recovery.sh` to validate every recorded job against
its plan, reproduce both summaries, and compare the [profile table](completion-bounds.csv)
and Lean certificate data with the Python calculations. The script uses
only Python and standard shell utilities. It does not generate new
signatures. Use `sh proofs/check.sh --wire` for the independent Lean
build and wire comparisons.

## Run

From the repository root, use a C11 compiler, Python 3, OpenSSL with ML-DSA
support and the Z3 shared library. The latter is needed only by the first test.

```sh
python3 tests/defensive_invariants.py --emit /tmp/lp-contracts
sh tests/field_conformance.sh
LP_SANITIZE=1 sh tests/field_conformance.sh
sh tests/held_recovery.sh 2 44 65 > /tmp/held.csv
python3 tests/held_summary.py 2 /tmp/held.csv
```

The public API test has a finite cap but can take several minutes. Its
session count is per mode. The compiler for these additional tests is `cc`.

## Correspondence with the Lean model

Use the [source checks](source-correspondence.md) for the C scalar
functions, field reader, [field writer](../verification/writer.md), sampler and [recovery wrapper](../verification/recovery.md). The [expanded-key proof](expanded-keys.md)
gives the successful-report result for each mode. The [held-key model](signer-accounting.md#reusing-one-handle)
checks the charging schedule and describes the assumptions behind the
corresponding count estimates.

## SMT obligations

The integer and bit-vector models are hand-written. The script checks four
file hashes so a source edit requires another review of the correspondence.
The solver must first report a satisfiable domain for each statement, then
an unsatisfiable conjunction of its premises and the negated conclusion.
An unknown result, malformed response or timeout fails the run. The emitted
SMT-LIB files can also be replayed with a separate solver supporting the two
logics. This is solver-based evidence. No new Lean certificate is implied.

* For each of 66 mode and profile combinations, the integer checks cover
  the reciprocal computation on every 32-bit input and digit recovery for
  every accepted position within a bin. The auxiliary variables for the
  product's high and low halves obey the division identity and remainder
  range. The final correction gives a nonnegative remainder below the
  modulus with an explicit quotient witness. Width and product limits are
  checked with Python integers.
* The sampler model projects the inner loop onto an arbitrary destination
  `k`. Only `j = i − k` can write that destination. After `i` words with
  `skipped` rejections, the kept count is `i − skipped`. On a prefix with
  at most 45 skips, unused cells are zero and an active write to the next
  cell has the effect of assignment. The step preserves the existing
  prefix and the zero tail. At 46 skips the draw must finish short even
  if every remaining word is accepted. The postcondition only checks the
  failure status in that case.
* The challenge checks bound the count, sign shift and selected indices.
  The bit-vector checks verify the two masked selections in order, including
  equal positions. They also cover the masked OR and byte clearing.
* The budget check is local to a single positive step. The reference tests
  separately exercise API behavior at zero and on exhaustion.
* For each attainable bit offset at seven widths, the field model checks
  reading the inserted value and leaving every other bit unchanged in a
  32-bit window. The model assumes a zero target interval for the OR packer.

## Executable checks

The field test uses an exactly sized buffer for eight adjacent fields.
At each of eight positions it tries every value at widths 3, 4, 6, 10,
13, 18 and 20. The surrounding bits start at one. A separate bit-by-bit
writer provides the expected bytes. Both the C reader and writer are
exercised. Some widths are used only for reading by the reference.

The held-key test creates one signer per session with a lifetime limit of
64 × 131,072 attempts. It follows the plan below in order. Each block has
four identical inputs followed by four variants. Only the application
prefix is populated. The 413-byte mode 44 block has 12 additional zero
bytes in the signed payload.

| Mode | Tags in order | Application bytes in order |
| --- | --- | --- |
| 44 | 1, 2, 6, 8, 10, 10, 12, 14 | 128, 256, 330, 384, 413, 425, 458, 487 |
| 65 | 1, 2, 6, 8, 10, 12, 14, 16 | 160, 320, 413, 480, 531, 573, 609, 640 |

Before each valid request, the test checks invalid length and zero limit
responses, including clearing the output. Calls on the valid request add
only the difference to the next cumulative cap. A valid signature must
recover the exact original bytes and pass a separate direct OpenSSL
verification using a freshly assembled frame of the original inputs.
Both paths rely on OpenSSL. The second path is independent of the C
reference's frame constructor and decoder. No key material, messages or
signatures are logged. Only public workload labels and success buckets
are written. Zero in the final column means ordinary exhaustion. A
conformance error stops the program. Different sessions will have
different outcomes. These two workload mixes do not measure relative
algorithm performance.
