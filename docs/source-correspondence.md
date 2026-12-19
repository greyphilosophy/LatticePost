# From the C expressions to Lean

Run these checks from the repository root with a C11 Clang on LP64,
OpenSSL headers, Python 3.10 or later and the pinned Lean toolchain.

```sh
python3 tests/source_scalars.py
python3 tests/source_loops.py
python3 tests/source_recovery.py
python3 tests/source_refinement.py
python3 tests/source_candidate.py
python3 tests/source_writer.py
python3 tests/source_hints.py
python3 tests/source_poly.py
python3 tests/source_key.py
python3 tests/source_sign.py
python3 tests/source_lifetime.py
sh proofs/check.sh --wire
```

The Python commands read both translations of `reference/latticepost.c`
and compare the output byte for byte with the committed Lean definitions.
They do not edit the files by default. For a deliberate source change,
inspect the C and the generated diff after using `--write` and recheck
the proofs. A new Clang AST format may require changes to the translators.
If the Clang distribution lacks `stddef.h` the scripts ask `cc` for the
system compiler's include directory.

The [memory checks](../verification/memory.md) use two additional inputs.
They extract definitions from the actual WP Typed solver tasks and compare
typed member ranges with native sizes and offsets. Follow the
[WP reproduction steps](../verification/README.md#reproduce) for these checks.

[Intermediate memory](../verification/refinement.md) connects the extracted
field indices and recovery control tree to typed updates. The recovery
comparison checks ordered byte values, table lookups, bulk operations
and provider inputs on synthetic public calls. Packing and finishing
comparisons include reads of the previous contents at shared addresses.

## What is checked

[ScalarSource](../proofs/ScalarSource.lean) records nine functions in each
mode. [ScalarModel](../proofs/ScalarModel.lean) gives arithmetic operations
on naturals and integers. The mathematical definitions are total. The
theorems specify where they represent defined C operations.

| Source operation | Checked property |
| --- | --- |
| `radix`, `lp_bytes`, `width` | [All 256 input bytes](../proofs/ScalarProfiles.lean) match the profile decoder and both capacity tables. The index is below 34. The divisor is positive and the two widths agree on recognized tags. Never call `width` on an invalid tag. |
| `subtract_q`, `reduce`, `center`, `mul`, `high` | [ScalarField](../proofs/ScalarField.lean) checks the conditional subtraction below 3Q, reduction on [−Q, 2Q), centering and both digit maps on canonical inputs. The product of two canonical inputs fits in 46 bits. |
| `residue` | [ScalarResidue](../proofs/ScalarResidue.lean) proves equality to the remainder for every 32-bit word and every 32-bit divisor above one, using the specified reciprocal. |
| `field` | [SourceField](../proofs/SourceField.lean) identifies the emitted digit for widths 3, 4, 6, 10, 13, 18 and 20. The field array must fit the buffer and its total bit length must fit a 32-bit offset. |
| `put_field` | [WriterContract](../proofs/WriterContract.lean) characterizes the byte updates, including shared bytes. [Both callers](../verification/writer.md) preserve surrounding data and produce the specified bytes on cleared storage. |
| `sample` | [SourceSample](../proofs/SourceSample.lean) proves exact equality to the mask sampler, including the failure result, for every 4,276-byte or 5,300-byte input and every supported profile. |
| `decode` | [RecoveryLoops](../proofs/RecoveryLoops.lean) checks the descending scan and in-place byte updates. [RecoveryLayout](../proofs/RecoveryLayout.lean) proves both packet decoder results. |
| `roots`, `ntt`, `inverse`, `dot`, `product` | [PolySource](../proofs/PolySource.lean) supplies the integer expressions. [PolyTransform](../proofs/PolyTransform.lean) verifies the stages on finite arrays. [PolyAccess](../proofs/PolyAccess.lean) checks the root cache and logical access order. |
| `expand_matrix`, `expand_key` | [KeySource](../proofs/KeySource.lean) supplies the extracted operations. [KeySetup](../proofs/KeySetup.lean) identifies successful installation and all stored arrays. [KeyAccess](../proofs/KeyAccess.lean) checks the comparison order. |
| `lp_new`, `lp_free` | [LifeSource](../proofs/LifeSource.lean) records the constructor tree for both builds. [LifeControl](../proofs/LifeControl.lean) and [LifeOwn](../proofs/LifeOwn.lean) check publication and ownership through the [final destructor](../verification/lifetime.md). |
| `lp_sign` | [CallerSource](../proofs/CallerSource.lean) records the guards. [CallerLoop](../proofs/CallerLoop.lean) and [CallerRelease](../proofs/CallerRelease.lean) relate the two budgets, charged draws and recovery to the [installed key](../verification/keys.md). |
| `attempt` coefficient loops | [PolyCoefficients](../proofs/PolyCoefficients.lean) calculates the three finishing arrays. [PolyBytes](../proofs/PolyBytes.lean) joins those calculations to the payload, random byte buffer, commitment and finishing operations under the [expanded-input assumptions](../verification/polynomials.md). |
| `finish_trial` residuals and hint stores | [HintSource](../proofs/HintSource.lean) supplies the decisions and stores. The [finishing proof](../verification/hints.md) covers the status, all suffix bytes, hint readback and ordered output accesses. |
| `encode`, `finish_trial`, signing loop | [CandidateSource](../proofs/CandidateSource.lean) supplies encoder and guard expressions. The [candidate proof](../verification/candidates.md) covers checks before publication and the retry model. |
| `lp_recover` | [RecoveryControl](../proofs/RecoveryControl.lean) interprets the generated control tree. [RecoveryPath](../proofs/RecoveryPath.lean) proves conditional ordinary acceptance and paired observations. See the [recovery guide](../verification/recovery.md) for assumptions. |

For `field` and `sample`, [LoopSource](../proofs/LoopSource.lean) contains
the field expression, load, guards, indices, update expressions and final
test. The translator also requires the expected loop nesting, statement
order, increments, clearing operation and array sizes. [SourceWords](../proofs/SourceWords.lean)
checks the byte loads and cutoff. [SourceFor](../proofs/SourceFor.lean)
shows that bounded iteration visits the specified ranges and that the
guard fails on exit. [SourceStore](../proofs/SourceStore.lean) checks
each masked write, with an in-bounds destination in a correctly sized
array. [SourceStep](../proofs/SourceStep.lean) relates iteration to the
array model. On failure the result is `none`. This comparison concerns
published results and says nothing about the contents of a discarded array.

## Trust boundary

The Clang frontend, system headers, the small Python translators and the
mapping of their output to C semantics require review. They assume the
specified integer widths, valid disjoint objects, a zeroed output array
after `memset`, ordinary byte loads and sequential execution. Integer
promotions, defined shifts, signed ranges and unsigned wrap must be reviewed
when changing an expression. For example, the model uses a natural shift
for a byte moved left. The byte bounds show why this fits here. A total
Lean array lookup or division alone would give no evidence that the C
access or division is defined.

The proofs cover the displayed expressions and explicit loop models.
The translation itself has no formal correctness proof. A separate
[WP suite](../verification/README.md) checks selected control, buffer and
arithmetic properties in the C bodies and their callers. The
[trace model](../verification/flow.md) fixes an observation policy.
Provider internals, compilation, physical timing and erasure remain outside
these results. The [defensive test suite](defensive-recovery.md)
provides separate executable and solver checks.
