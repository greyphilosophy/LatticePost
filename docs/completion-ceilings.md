# Upper bounds for an honest signing job

How likely is one fixed payload to finish in a given number of attempts?
The following bounds apply to **each fixed expanded key and fixed
challenge expansion source**. The commitment oracle is a separate
uniform random table, independent of both and of the private bytes.
Draw it once and reuse it throughout the job. Use fresh independent
uniform private bytes at each attempt. Allow a short mask or challenge
to terminate the job immediately.

| Mode | Payload | One attempt | By 512 attempts | By 131,072 attempts |
| --- | ---: | ---: | ---: | ---: |
| 44 | 425 bytes | ≤ 0.229% | ≤ 69.072% | ≤ 100% |
| 65 | 640 bytes | ≤ 0.049% | ≤ 21.898% | ≤ 100% |
| 44 | 1,152 bytes | ≤ 2⁻³⁹³ | ≤ 2⁻³⁸⁴ | ≤ 2⁻³⁷⁶ |
| 65 | 1,440 bytes | ≤ 2⁻³²³ | ≤ 2⁻³¹⁴ | ≤ 2⁻³⁰⁶ |

A ceiling of 100% gives no information. The last two rows are stronger
than the [fixed-source bounds](largest-profiles.md) because here we
average over the ideal commitment table. The [lower bounds](completion.md)
also average over expanded key generation and impose their own conditions
on the expansion source. The [joint interval results](completion.md#what-the-profile-table-certifies)
apply both bounds to a common finite experiment. None of these estimates
measures signature security.

## Why the key can be fixed

Write $g=(W/(W+2\beta))^d$ for the fraction of offsets in the response
box for a fixed challenge. Each mask determines an address before its
first lookup. Averaged over uniform tables, that lookup gives a uniform
seed. At most a fraction $g$ of the offsets can pass the interval check
for each seed. The other checks can only remove releases. A short mask
or challenge contributes zero. [GuardTable](../proofs/GuardTable.lean)
and [GuardInput](../proofs/GuardInput.lean) transfer this count to
actual private buffers in [44](../proofs/Guard44.lean) and
[65](../proofs/Guard65.lean).

Conditional on the table, let $p$ be the fraction of private buffers
that release. Counting every failed draw as a retry gives an upper
bound $1-(1-p)^n$. The first-read calculation gives $\mathbb E p\le g$.
Convexity of $x^n$ on nonnegative inputs gives

$$
\Pr[\text{release by }n]\le 1-\mathbb E[(1-p)^n]\le 1-(1-g)^n.
$$

This avoids any assumption that repeated lookups have fresh answers.
[GuardMean](../proofs/GuardMean.lean) and [GuardMass](../proofs/GuardMass.lean)
prove the inequalities with integer counts, including cap zero.

## Reproduce the table

Run `python3 tests/completion.py --csv`. The `upper_*` columns round up.
An `exponent_*` value $e$ certifies an upper bound $2^{-e}$.
The tests compare the reported values with [GuardNumbers](../proofs/GuardNumbers.lean).
Running `python3 tests/completion.py --lean` prints that file's contents.
After any intentional change, rerun `sh proofs/check.sh`.

[GuardGrid](../proofs/GuardGrid.lean) rounds the no-release fraction
down on a binary grid with 1,024 fractional bits after each squaring.
[GuardEntries](../proofs/GuardEntries.lean) relates both output formats
to the counts. [GuardResults44](../proofs/GuardResults44.lean) and
[GuardResults65](../proofs/GuardResults65.lean) check the tags, lengths
and all 198 bounds in the kernel. The application to the byte counts uses
the `reported` theorems. Their assumptions concern honest operation in
the model. A concrete hash implementation requires separate justification.
