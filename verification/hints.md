# From C hint decisions to a complete signature suffix

[The two mode theorems](../proofs/HintModes.lean) compare the extracted
finishing operations with Lean's `finish44` and `Mode65.finish` on every
input in the [C contract](checks.h.acsl). They cover both outcomes.

- On success, the status is true. Prepending the same seed gives exactly
  the bytes of `Sign44.packSig` or `Wire.packSig`, including the response,
  hint indices, padding and cumulative row counts.
- On rejection, the status is false and every byte after the seed is zero.
  The mask applies even when an earlier check failed or the running count
  crossed 255. The seed lies outside the buffer passed to `finish_trial`.

| Mode | Response bytes | Hint slots | Row counts | Total suffix bytes | Slot updates per call |
| --- | ---: | ---: | ---: | ---: | ---: |
| 44 | 2,304 | 80 | 4 | 2,388 | 81,920 |
| 65 | 3,200 | 55 | 6 | 3,261 | 84,480 |

## Why a zero byte can be a hint

Each row contains 256 coefficients. A marked coefficient contributes its
index within that row. For example, marks at global positions 0, 255 and
256 produce slot bytes **0, 255, 0**. The first two row counts are **2, 3**.
If the other rows are empty their counts remain 3. The row counts
distinguish the two genuine zero indices from the unused zero padding.

The C loop scans every slot at every coefficient. The update selects one
slot only when the coefficient is marked and the prior count equals that
slot's index. It then increments the count for a mark and writes the new
count to the current row's endpoint. The final write in each row supplies
the cumulative count. A count above the capacity sets the rejection flag.
Only the endpoint byte can wrap at 256. The full count and the rejection
flag survive that wrap.

## Review path

1. [Source extraction](../tests/source_hints.py) checks the pinned
   `finish_trial` tree in both Clang builds. It emits the [typed arithmetic,
   stores and layouts](../proofs/HintSource.lean).
   [HintExpressions](../proofs/HintExpressions.lean) proves the high-part
   comparison and the two strict residual guards, including reduction of
   negative inputs. [HintChecks](../proofs/HintChecks.lean) relates the
   response checks and the full vectors of decisions to the reference.
2. [HintStores](../proofs/HintStores.lean) checks each masked OR update,
   the untouched remainder of a partial scan, counter arithmetic and byte
   indices. [HintProgram](../proofs/HintProgram.lean) relates the complete
   memory after each iteration to the existing [sparse scan](../proofs/HintScan.lean).
   It proves preservation of all bytes outside the hint area.
3. [HintSuffix](../proofs/HintSuffix.lean) starts with a cleared suffix,
   runs the [response stores](writer.md), then runs the hint updates in the
   same memory. It combines the failure flags and applies the final mask.
   [HintOrder](../proofs/HintOrder.lean) proves that grouping the flags
   gives the same status as accumulating each pair of residual failures and
   the weight check in C order, even after an earlier failure.
   [HintArray](../proofs/HintArray.lean) proves the executable array version
   agrees with that functional memory.
4. [HintRecovery](../proofs/HintRecovery.lean) proves the accepted tail
   unpacks to the computed decisions. With the prepared message intervals
   and the documented response bounds, the resulting packet has the
   [candidate recovery guarantee](candidates.md) before any verifier reply.
   Publication still requires the verifier and final comparison to succeed.
5. [HintAccess](../proofs/HintAccess.lean) proves equality of the ordered
   output operations for arbitrary hint patterns and initial memory in
   the same layout. Each coefficient contributes one read and OR-store
   per slot and one row assignment. This includes over-capacity histories.
   The result covers these source operations only. Timing, physical leakage,
   provider internals and the privacy of retry outcomes remain open.

## What the C proof covers

Frama-C WP checks the exact reduction formula, the comparison producing the
hint, the changed and unchanged regions during the inner scan, the running
weight bound, the current endpoint byte, the successful final count bound,
the visit counts and masking. The [coverage report](coverage.md) includes
both modes. Lean proves the complete byte comparison by interpreting the
extracted operations and the loop order checked by the translator.

These are separate proof systems. The [source mapping](../docs/source-correspondence.md),
loop interpretation, ACSL correspondence and external contracts require
review. The finishing theorems take the input vectors, width and seed as
given. The [polynomial proof](polynomials.md) derives these inputs in the
single-attempt model from expanded data, a payload, a supplied random
byte buffer and a common hash source. The raw key and provider boundaries
remain separate.

The [refinement proof](refinement.md#signing-byte-operations) also relates
each suffix update to the WP byte chunk. The C comparison records every
read and write of the suffix, including temporary endpoint counts, before
checking the result of the final mask.

## Reproduce

Use the [verification instructions](README.md#reproduce). The source check
is `python3 tests/source_hints.py`. The `--wire` suite runs the
[finishing comparison](../tests/hint_path.py) for 26 public patterns per
mode. It passes identical synthetic inputs to [C](../tests/hint_path.c)
and [Lean](../tests/HintCases.lean) and compares both outputs to bytes
constructed directly from the chosen positions. The cases include empty
rows, row boundaries, the capacity and its neighbors, counts 255 through
257, all positions marked, both signs of each strict guard and the two
extremes of the reduction input range. The C harness checks both adjacent
guard bytes and all three visit counts. Set `LP_SANITIZE=1` to run that
harness with address and undefined-behavior sanitizers.
