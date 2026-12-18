# Bounds for signing completion

Fix one profile and one payload before drawing the key. Use the expanded
matrix experiment with a uniformly sampled matrix, independent uniformly
sampled short secrets, fresh uniform offsets and a separate uniform
challenge hash table. Each expansion maps a seed to exactly the required
number of signed **distinct** positions. Fix the expansion independently
of the matrix, secrets and challenge table. The frame digest may depend
on the key but is independent of the challenge table. There are no
outside reads and no earlier jobs.

Let $d=256\ell$, $W$ be the interval width and
$g=(W/(W+2\beta))^d$ be the probability of passing the interval check.
**One attempt succeeds with probability at least $\lambda g$ averaged
over setup**, where $\lambda=0.286$ for mode 44 and $\lambda=0.256$
for mode 65. For $n$ attempts on the same key with the same message,

$$
\Pr[\text{completion by }n] \ge
\lambda\bigl(1-(1-g)^n\bigr)-n^2 2^{-e}
\ge \lambda\,\frac{ng}{1+ng}-n^2 2^{-e}.
$$

Here $e=2280$ for ML-DSA-44 and $2301$ for ML-DSA-65.
Lean checks both lower bounds for a shared table. Use zero when the
expression is negative. The single-attempt result needs
no error term since a single first lookup has a uniform answer.

| Mode | Payload bytes | One attempt | By 512, rational | By 512, geometric | By 131,072, geometric |
| --- | ---: | ---: | ---: | ---: | ---: |
| 44 | 330 | 0.7418% | 26.597% | 28.599% | 28.599% |
| 44 | 425 | 0.0654% | 15.433% | 19.754% | 28.599% |
| 65 | 413 | 1.4530% | 24.748% | 25.599% | 25.599% |
| 65 | 640 | 0.0123% | 5.072% | 5.605% | 25.599% |

These lower bounds are rounded down. At 425 bytes the geometric
calculation gives 19.754% by attempt 512, compared with 15.433% from
the rational estimate. The bounds level off near $\lambda$ because
the proof permits some keys to have zero chance of success.
The [finite proofs](#machine-checked-finite-buffers-for-both-modes) and a
[separate argument for both modes](#finite-signing-buffers-in-an-ideal-experiment)
treat exhaustion. The C signer, adaptively chosen messages, key generation
from a seed, and concrete SHAKE require additional arguments.

## Conditioning on the interval check

In the fresh-seed experiment, fix the challenge $c$. Each of the $W^d$
possible responses in the payload box has one mask preimage because the
shift in each coordinate has magnitude at most $\beta$. The interval check
therefore passes with probability $g$ for every key and challenge. Given
passage, $z$ is uniform on that box independently of the key. The box
ensures the response norm bound. The residual used in the remaining
checks is $r=Az-ct$, where $t=As_1+s_2$.
The [44 arithmetic](../proofs/Sign44.lean) and
[65 arithmetic](../proofs/Residual.lean) establish the identity.

| Mode | $\ell$ | $k$ | $\eta$ | $\tau$ | $\gamma$ | $\beta$ | $\omega$ | $W_{\min}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 44 | 4 | 4 | 2 | 39 | 95,232 | 78 | 80 | 511 |
| 65 | 5 | 6 | 4 | 49 | 261,888 | 196 | 55 | 2,047 |

## Why two uniform vectors can be used here

All 256 transform points $\alpha$ satisfy $\alpha^{256}=-1$ modulo
$q=8380417$. At a fixed point, the probability that one short polynomial
evaluates to zero is at most $(2\eta+1)^{-2}$. Fix all coefficients except
indices 0 and 128. A collision among the remaining choices forces
$x+y\alpha^{128}=0$ for two differences with magnitudes at most $2\eta$.
Thus $x^2+y^2=0$ modulo $q$, and $2(2\eta)^2<q$ forces both differences
to vanish. All $\ell$ short polynomials are independent.

If $s_1(\alpha)$ is nonzero, choose one nonzero coordinate. Fix the response
in this column, which determines the scalar required for proportionality.
In each other column a prescribed evaluation fixes its constant coefficient
once the others are chosen. Its probability is at most $1/W$. A union bound
over roots puts the probability of any rank loss below

$$
256\left((2\eta+1)^{-2\ell}+W^{-(\ell-1)}\right)<1/1000.
$$

On the complementary event fix $s_1,s_2,z,c$. This conditioning has left
$A$ uniform. At each root, for each independent row, the two inner products
with $s_1,z$ are jointly uniform by rank two. Invert the transform and apply
the bijection $(As_1,Az)\mapsto(t,Az-ct)$. Thus **the whole pair** $t,r$ is
uniform and independent in this conditional experiment. This argument
averages over the matrix. It cannot be repeated after fixing a public key.

## Counting the remaining checks

There are $N=256k$ coordinates. Discard the single extra residue in each
$t$ coordinate by keeping $0,\ldots,q-2$. Since $q-1=1023\cdot8192$,
the centered low digits $t_0$ are then independent uniforms on
$[-4095,4096]$. Also require the strict low-part check in each coordinate
of $r$. Each of $m=(q-1)/(2\gamma)$ high cells supplies exactly
$L=2(\gamma-\beta)-1$ accepted low digits, including the cell straddling
zero. The probability of both restrictions is

$$
C=\left(\frac{(q-1)mL}{q^2}\right)^N.
$$

It exceeds 0.429 and 0.315 in modes 44 and 65 respectively. The discarded
extra residue is just a sufficient restriction in this calculation.

Each centered adjustment $V=(ct_0)_i$ is a signed sum of $\tau$ independent
low digits because the positions of $c$ are distinct. Its magnitude is
at most $4096\tau<q/2$. Different coordinates may be dependent.
Let $S$ be a sum of $\tau$ independent uniforms on $0,\ldots,8191$.
Reflect every negatively signed digit. Then $V$ has law $S-D$ for
$4095\tau\le D\le4096\tau$. Symmetry and convexity bound
$\mathbb E|V|$ by its value at either endpoint. For $j=0,1$ put

$$
B_j(x)=\sum_{i=0}^{\min(\tau,\lfloor x/8192\rfloor)}
(-1)^i \binom{\tau}{i}\binom{x-8192i+\tau+j}{\tau+j},
$$

with zero for $x<0$. By inclusion-exclusion on the upper word limits,
$B_0(x)$ counts words with $S\le x$. Adding one slack variable gives
$B_1(x)$, the sum of $(x+1-S)_+$ over all words. Using
$|a|=a+2(-a)_+$ at the endpoint and symmetry for the two tails gives

$$
\mathbb E|V|\le \tau/2 + 2 B_1(4095\tau-1)/8192^\tau,\qquad
\Pr[|V|\ge\gamma]\le 2 B_0(4096\tau-\gamma)/8192^\tau.
$$

The resulting upper bounds are 11,799 and $10^{-11}$ in mode 44,
13,222 and zero in mode 65. For the latter use $49\cdot4096<261888$.

For any fixed adjustment $V$, at most $|V|$ of a cell's $L$ retained
residues change their high digit. A first-moment argument uses linearity
of expectation and Markov's inequality to bound the chance of an
adjustment failure or too many hints by

$$
N\Pr[|V|\ge\gamma]+\frac{N\mathbb E|V|}{L(\omega+1)},
$$

using the uniform coordinate bounds above. This gives 21.6% and 30.7%
conditional pass fractions.

The [variance calculation](completion-variance.md) improves those
fractions to **67.0% and 81.6%**. Each input digit affects at most
$\tau$ adjustments. Conditional on the adjustments, the residual
digits are independent. These two facts bound the variance of a
quantity that dominates the hint count. Multiplying the resulting
lower bounds by the cell mass $C$ and the rank allowance $999/1000$
gives the stated factors $\lambda$ after rounding down.

## Retries without changing keys

In the fresh-seed experiment let $p_K$ be the one-trial success probability
conditional on the setup. The attempts up to the first success use fresh
independent masks and seeds, and a rejection leaves the table unchanged.
Since $0\le p_K\le g$, the geometric sum gives
$1-(1-p_K)^n\ge(p_K/g)(1-(1-g)^n)$. Average this inequality over setup.
Replacing $p_K$ by its mean inside the power would give the wrong direction.

To return to the actual mask-dependent ideal lookup, use the
[44 simulation](../proofs/Simulation44.lean) or
[65 simulation](../proofs/WideSimulation.lean) on the binary test that
stops on success or at the cap. It makes no outside reads. Apply the bound
for each fixed secret and independent expansion law, then average. The loss
is $n^2/2^e$. This is the only step that changes the hash experiment.

## What Lean checks

The starting points are [SharedYield44](../proofs/SharedYield44.lean)
and [SharedYield65](../proofs/SharedYield65.lean). In each mode
`singleTable` gives the one-attempt bound and `sharedTable` gives the
rational bound with the repeated-lookup correction.
[JobGeometric](../proofs/JobGeometric.lean) rescales the two sample spaces
before applying the same-key mixture inequality. Its specializations
[Geometric44](../proofs/Geometric44.lean) and
[Geometric65](../proofs/Geometric65.lean) give `geometricTable`. The
recurrence `wins D G (D-G) n` counts $D^n-(D-G)^n$ successful paths.
All three results use exact counts. Divide by the positive population
of padded experiments and use
$G=W^d$, $D=(W+2\beta)^d$, $g=G/D$. There is no query ceiling for this
honest job. A longer cap can make the displayed bound vacuous.

| Step | Machine-checked argument |
| --- | --- |
| Low digits and hint crossings | [CompletionCells](../proofs/CompletionCells.lean) checks the two cell counts and handles the wrap at zero. [WordCounts](../proofs/WordCounts.lean) proves the inclusion-exclusion identities `cdf` and `slack`. [SignedWords](../proofs/SignedWords.lean) bounds every sign pattern using reflection. |
| Signed polynomial action | [ActionLaw](../proofs/ActionLaw.lean) and [Adjustment](../proofs/Adjustment.lean) connect the distinct challenge positions to the digit sums. [YieldNumbers](../proofs/YieldNumbers.lean) checks the numerical inequalities. |
| Remaining checks | [PostUniform](../proofs/PostUniform.lean) gives a first-moment estimate. [StrongerPost](../proofs/StrongerPost.lean) uses [variance](completion-variance.md) to improve it. [UniformCells](../proofs/UniformCells.lean) charges the discarded cells, leaving at least 287/1000 and 257/1000. |
| Uniformity and rank | [CoordinateSwap](../proofs/CoordinateSwap.lean) and [TwoPivots](../proofs/TwoPivots.lean) supply the changes of variables for `pairUniform` in [44](../proofs/MatrixPost44.lean) and [65](../proofs/MatrixPost65.lean). [RootDigits](../proofs/RootDigits.lean), [RootFibers](../proofs/RootFibers.lean) and [RankLoss](../proofs/RankLoss.lean) bound loss across roots. [BoxRate44](../proofs/BoxRate44.lean) and [BoxRate65](../proofs/BoxRate65.lean) include that loss in $\lambda$. |
| Interval and retries | [GateCounts](../proofs/GateCounts.lean), [RetryLaw](../proofs/RetryLaw.lean) and [FiniteYield](../proofs/FiniteYield.lean) support `singleAttempt`, `repeated` and `rational` in [HonestYield44](../proofs/HonestYield44.lean) and [HonestYield65](../proofs/HonestYield65.lean). Here the sequence of distinct-position challenges is supplied independently of setup and masks. |
| One table, one key | [JobCounts](../proofs/JobCounts.lean), [JobRates](../proofs/JobRates.lean) and [SharedJob](../proofs/SharedJob.lean) handle the first release and the lookup error. The shared-table theorems above apply to actual mask-dependent addresses in the ideal experiment. |

## What the profile table certifies

The finite experiment below has the same release count at both ends
of each interval. At 512 attempts the following bounds hold after
rounding the endpoints outwards.

| Mode | Profile | Payload | Lower bound | Upper bound |
| --- | ---: | ---: | ---: | ---: |
| 44 | 10 | 425 bytes | 19.754% | 69.072% |
| 65 | 16 | 640 bytes | 5.605% | 21.898% |

These are mathematical bounds on one probability averaged over the
expanded setup, shared tables and private bytes. A particular key can
behave differently. The [upper bounds](completion-ceilings.md) also
hold when the key and expansion source are fixed and the commitment
table and private bytes remain random.

[Interval44](../proofs/Interval44.lean) and
[Interval65](../proofs/Interval65.lean) prove both endpoints for all
66 profiles at 1, 512 and 131,072 attempts. Each `interval` theorem
also proves a positive population and a positive number of successful
paths. [ByteCounts](../proofs/ByteCounts.lean) equates counts on
padded byte and word tapes. [ByteTranscript44](../proofs/ByteTranscript44.lean)
connects the mode 44 transcript to the sequential signer, including
fatal buffer exits. Mode 65 uses that signer directly.

The [full table](completion-bounds.csv) includes all 66 profiles.
Run `python3 tests/completion.py --csv` to regenerate it. Each suffix
is an attempt cap. The `ideal_*` and `finite_*` columns round down,
and `upper_*` rounds up. The `exponent_*` columns express upper bounds
as powers of two. For the finite columns the retained mask fraction
is bounded below by $\max(0,1-n2^{-a})$. At ten significant digits the
ideal and finite lower bounds can print identically.

[LowerGrid](../proofs/LowerGrid.lean) rounds the probability of missing
the gate upwards with 1,024 fractional bits after every squaring.
[LowerCertificate](../proofs/LowerCertificate.lean) and
[LowerEntries](../proofs/LowerEntries.lean) compare the retained and
ideal counts to the printed digits using integer inequalities.
[LowerResults44](../proofs/LowerResults44.lean) and
[LowerResults65](../proofs/LowerResults65.lean) check the tags,
capacities and all 396 lower bounds in the kernel. The certificate
includes the shared-lookup allowance even for one attempt. The exact
one-attempt theorem has no such loss.

Run `python3 tests/completion.py` for independent checks and small
exhaustive examples. The tests regenerate both sets of Lean entries
from the CSV values. To reproduce [LowerNumbers](../proofs/LowerNumbers.lean)
use `python3 tests/completion.py --lean-floors`. To reproduce
[GuardNumbers](../proofs/GuardNumbers.lean) use
`python3 tests/completion.py --lean`. Run `sh proofs/check.sh --wire`
for the Lean proofs and executable comparisons.

## Machine-checked finite buffers for both modes

Each attempt uses a fresh independent buffer of uniform 32-bit words.
Independently draw one uniform table mapping each seed to 248 index
bytes. Fix the first eight sign bytes at each seed independently of this
table. Keep the same independent expanded setup, digest rule and shared
challenge hash table as above. The signer stops on a short buffer.
An ordinary rejection can retry.

| Mode | Words per attempt | Seed bytes | Mask loss exponent $a$ | Entire table loss exponent $b$ | Repeated lookup exponent $e$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 44 | 1,069 | 32 | 416 | 275 | 2,280 |
| 65 | 1,325 | 48 | 309 | 41 | 2,301 |

A conservative consequence of the integer bounds for $n$ slots is

$$
P_{\rm finite}(n)\ge (1-2^{-b})(1-2^{-a})^n
\max\left(0,\lambda(1-(1-g)^n)-n^2 2^{-e}\right).
$$

For one slot replace the maximum by $\lambda g$. The table loss covers
**all** seeds, including unused ones. In mode 65 the bound charges
$2^{384}$ possible seeds times the per-seed upper bound $2^{-425}$.
The resulting $2^{-41}$ is a conservative accounting loss in this
experiment. It bounds a whole table, independently of the attempt count.

[WordJobs44](../proofs/WordJobs44.lean) and
[WordJobs65](../proofs/WordJobs65.lean) compare finite word tapes to
ideal counts. The lower bound requires enough words even in unused slots.
[WordLaw65](../proofs/WordLaw65.lean) uses the checked array sampler
to obtain this comparison in mode 65. [FiniteCompletion44](../proofs/FiniteCompletion44.lean)
and [FiniteCompletion65](../proofs/FiniteCompletion65.lean) give the
integer inequalities `finiteFirst`, `finiteGeometric` and `finiteBound`.
They use the actual retained counts for a single attempt, the geometric
estimate and the rational estimate respectively. The mode 65 count
uses the [sequential signer](../proofs/SignerCount.lean) with the same
key, oracle and expansion table on all attempts.

[RetainedTables](../proofs/RetainedTables.lean) combines the mask counts
with the [whole-table bounds](finite-shortages.md) in both modes.
In mode 44 it also sharpens the earlier $2^{-177}$ allowance to
$2^{-275}$. Dividing by the full space sizes gives the formula above.
The tables describe ideal sources of randomness. The signer need never
allocate them.

## Finite signing buffers in an ideal experiment

The following written argument charges only expansion entries that the
job might use. This tightens the expansion allowance at ordinary caps
for each mode. Its displayed version uses the simpler rational
term, so the full bound can be smaller than the geometric one above.
It uses the actual mask-word and challenge-buffer sizes. Keep the independent
expanded setup and fixed payload. Supply independent uniform mask words for each attempt and a
separate independent table of uniform challenge expansions indexed by
seed. Given the first eight sign bytes, each table entry has 248 uniform
index bytes. Repeated seeds reuse the same entry. The digest is fixed
given setup and independent of these two tables. Model fatal exhaustion
as immediate failure. This statement still assumes working entropy,
correct arithmetic and verification, and no other failures.

Put $b=415$ in mode 44 and $b=308$ in mode 65. A convenient bound is

$$
P_{\rm finite}(n) \ge
\max(0,1-n2^{-b})\lambda\,\frac{ng}{1+ng}
-\binom n2\,2^{-e}.
$$

As before, negative bounds can be replaced by zero. The buffer loss is
a **factor** on the positive term. This matters even for very small $g$.
At $n=2^{128}$, the factor is at least $1-2^{-287}$ or $1-2^{-180}$,
respectively. These probabilities concern a **single honest job** without
outside queries. They give no guarantee for an adversarially selected
seed or for a particular deployed key.

### Proof

1. Pre-draw all $n$ mask tapes and $n$ independent uniform challenge
   seeds, including unused trials after the first success. Discard the
   whole schedule if any mask or expansion buffer would be short.
   This can only decrease completion. A mask misses with probability
   at most $2^{-416}$ in [44](../proofs/Mask44.lean) or $2^{-309}$
   in [65](../proofs/StreamBuffers.lean). The adjustment of each
   word by a uniform accepted digit preserves which words were kept.
   Thus conditional on enough words the first $d$ accepted residues
   are independent uniforms. See the swap in [StreamMask](../proofs/StreamMask.lean).
2. At a fresh independent seed the expansion miss probability is at most
   $2^{-433}$ in [44](../proofs/Challenge44.lean) or $2^{-321}$ in
   [65](../proofs/StreamBall.lean). Use a union bound over the $n$
   slots. Independence between misses is unnecessary. This leaves
   mass at least $\max(0,1-n2^{-b})$.
3. Fix the good sequence of challenges and the mask success flags,
   leaving the offset values, secrets and matrix random. The
   [distinct-position lemma](../proofs/SparseChallenge.lean) applies to
   each expansion. For every slot $i$ the single-attempt result gives
   $\mathbb E_K p_i(K)\ge\lambda g$ and $0\le p_i(K)\le g$.
   Conditional on the setup the offsets are independent. Thus
   $P_{\rm finish}(K)=\sum_{i=1}^n p_i(K)\prod_{j<i}(1-p_j(K))$
   is at least $\sum_i p_i(K)(1-g)^{i-1}$. Average this and use the
   same rational bound as before. No identically distributed challenges
   are required.
4. Return to a single independent uniform challenge hash table indexed
   by the digest and commitment. All candidate addresses are determined
   by setup and masks before any answer. On full masks, couple the
   table to the independent seeds by giving the first occurrence of
   each address its pre-drawn answer. Reuse that answer on repetitions.
   Complete unread cells independently. This has the required table law.
   A discrepancy on a counted schedule requires a repeated address.
   Bound that event **before** conditioning on successful expansions.
   Given the matrix and full mask flags, a second independent mask hits
   a specified address with probability at most the peak for that matrix.
   Averaging over matrices gives $2^{-2280}$ in
   [44](../proofs/Peak44.lean) or $2^{-2301}$ in
   [65](../proofs/WideProfiles.lean). The union over unordered pairs
   accounts for the last term.

[FiniteYield](../proofs/FiniteYield.lean) proves the sequence inequality,
its summation over good schedules, the union allowance and the two
dyadic roundings. The coupling in step 4 with its unordered-pair loss
and the complete derivation for these finite schedules remain written
arguments. The finite Lean theorems for both modes above use the
more conservative whole-table restriction and the squared-cap loss.
