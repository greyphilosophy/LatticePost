# Finite sampling during honest operation

These bounds concern one specific reason an honest operation can stop.
An ordinary coefficient rejection is a retry. A short buffer triggers
a stop. The bounds below do not cover allocation errors or a failed
randomness or hash provider.

| Event in the uniform finite model | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| One private mask draw is short | ≤ 2⁻⁴¹⁶ | ≤ 2⁻³⁰⁹ |
| At least one public matrix polynomial is short | ≤ 2⁻⁵⁷⁸ | ≤ 2⁻⁵⁷⁷ |
| At least one short-vector polynomial needs more than 500 bytes | ≤ 2⁻²¹⁸¹ | ≤ 2⁻²⁷⁷ |
| One challenge needs more than 248 index bytes | (2⁻⁵³², 2⁻⁵³¹] | (2⁻⁴²⁶, 2⁻⁴²⁵] |
| Any entry of the entire challenge index table is short | ≤ 2⁻²⁷⁵ | ≤ 2⁻⁴¹ |

The last row is a conservative way to account for reuse of a fixed
table. It takes a union over all 256³² or 256⁴⁸ seeds, respectively.
It is not a measured probability for any particular call. None of the
exponents in this table measures computational hardness.

## Challenge recurrence

Let F(n,r) count unfinished strings of n more bytes when r insertions
are still needed. The initial values are F(n,0) = 0 and F(0,r) = 1
for r positive. With k+1 still needed, k byte values leave the state
unchanged and 256−k advance it. Thus

`F(n+1,k+1) = k F(n,k+1) + (256−k) F(n,k)`.

[ExpansionCount](../proofs/ExpansionCount.lean) proves the exact count
by splitting the tuple enumeration at its first byte.
[ExpansionTable](../proofs/ExpansionTable.lean) proves the row algorithm
computes that recurrence and checks both integer intervals in the kernel.
[ExpansionBound](../proofs/ExpansionBound.lean) identifies the recurrence
with the fixed array scans for 39 and 49 insertions. Sign bits can vary
without changing the number of insertions. [ExpansionTables](../proofs/ExpansionTables.lean)
checks the union bounds against the two table definitions.

## Setup and mask assumptions

[SetupLaw](../proofs/SetupLaw.lean) gives an exact cross-multiplied
conditional uniformity identity over the successful inputs. Interpreting
it as conditional probability needs positive successful mass.
[FiniteTable](../proofs/FiniteTable.lean) and [SetupRates](../proofs/SetupRates.lean)
bound the total failed mass. They count all 16 or 30 matrix polynomials
and all 8 or 11 short polynomials before rounding the bounds. The short
prefix describes a sampling experiment. It is separate from the
[expanded key checks](expanded-keys.md) applied to a real provider key.

The per-mask results use [Mask44](../proofs/Mask44.lean) and
[StreamBuffers](../proofs/StreamBuffers.lean). Reading these counts as
probabilities requires uniform input words. The exact conversion to
four-byte inputs is proved in [InputWords](../proofs/InputWords.lean).
All results concern the specified mathematical models. Recheck with
`sh proofs/check.sh`.

## Connecting successful setup to a job

[UniformBytes](../proofs/UniformBytes.lean) changes variables from raw byte
strings to words. It counts the unused byte for each matrix polynomial
as a factor of 256. [SetupPair](../proofs/SetupPair.lean) combines the
independent short and matrix experiments. For any score on the resulting
key, the total score over all prefix pairs, with zero on failure, times
the number of ideal keys equals the number of successful prefix pairs
times the sum of that score over the ideal keys.

[SetupCompletion44](../proofs/SetupCompletion44.lean) and
[SetupCompletion65](../proofs/SetupCompletion65.lean) apply this identity
to the same-key ideal-table job counts. A single expansion function must
use distinct positions for every seed. The bounds retain the existing
collision allowance and gate estimates. These theorems do not replace
the hash and key provider by independent tables in an actual deployment.

[FiniteSetup44](../proofs/FiniteSetup44.lean) and
[FiniteSetup65](../proofs/FiniteSetup65.lean) apply the same change of
variables to the [finite-buffer job](completion.md#machine-checked-finite-buffers-for-both-modes).
Their `exactWins` counts both setup and job failures as zero releases.
The `finiteSetup` inequalities keep the exact setup mass, usable table
count and retained mask count. Under the independent uniform prefix
experiment multiply the displayed finite job bound by

| Mode | Conservative setup retention |
| --- | --- |
| 44 | $(1-2^{-2181})(1-2^{-578})$ |
| 65 | $(1-2^{-277})(1-2^{-577})$ |

The short-vector prefix length is a property of this experiment. It
does not constrain a provider that supplies an expanded key.
