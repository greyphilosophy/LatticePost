# What supports the SelfTargetMSIS assumption?

**No 128-bit work bound follows from the evidence reviewed here.** The direct reduction [in §7.1](security-proof.md#71-direct-polynomial-oracle) is a classical probability theorem. Its largest unresolved term concerns a solver that can choose its oracle input. The results below explain why oracle query limits alone cannot settle the question and give a concrete bound for a restricted class of solvers.

## The exact claim we need

Work over $R=\mathbb F_{8380417}[X]/(X^{256}+1)$. The public block $[A\mid b]$ is uniform, with $A$ of size $6\times5$ and $b$ a column of six polynomials. The independent oracle $J$ returns a uniformly random signed weight-49 polynomial. At a winning label $(\mu,\alpha w)$, where $\alpha=523776$ and $w$ has 1536 digits in $[0,15]$, the solver must supply

$$
c=J(\mu,\alpha w),\qquad Az+u=\underbrace{\alpha w-bc}_{t}\pmod q,
\qquad \|(u,z,c)\|_\infty\le724481.
$$

The [actual direct judge](../proofs/PolynomialTarget.lean) checks the syndrome. Its domain uses the public digest and the full syndrome, while the reduction visits only grid labels. This is a restriction of the polynomial SelfTargetMSIS game in [Dilithium v3.1, §§6.1–6.2.1](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf#page=24). A hardness bound for the larger game would suffice. A bound for just the solver in our reduction would also suffice.

The [work test](security-budget.md#two-conditional-results) allocates at most $1/4$ to this success probability through the full one-run reduction cost corresponding to $2^{128}$ units of adversary work. The other terms have separate budgets. The small-probability test asks instead for at most $2^{-129}$ at its own caps. A work estimate for a particular method provides neither guarantee.

## How close are the published estimates?

| Source | Quantity at the middle parameter set | Scope |
| --- | --- | --- |
| [Dilithium v3.1, Table 1, Eq. (13) and Appendix C.3](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf) | 186 classical Core-SVP bits at 724481 | The designers estimate a lattice proxy. The specification explicitly treats the classical forking loss as too large for parameter selection. |
| [Xia, Wang and Gu, §8.1, Table 3](https://opencryptology.org/2025/1176/versions/20260428T172000Z.pdf#page=25) | 223.4 and 216.4 in log base two of modeled gates | Optimized single-target rows at 724481, in the AGPS20 and MATZOV22 models respectively. The problem is inhomogeneous SIS with a random target. |
| [Same paper, Table 6](https://opencryptology.org/2025/1176/versions/20260428T172000Z.pdf#page=28) | 186.0 in log base two of modeled gates **per call** | Batch estimate with shared preprocessing and $2^{32}$ queries. This is a different metric from the 186 above. It does not give a one-key success curve for adaptively chosen labels. |

These are published model outputs. We have not converted gates into Core-SVP units or treated modeled costs as lower bounds. Definitions 11–12 in the second paper use scalar matrices and uniform targets. Our matrix has a ring structure and the last column is public. [Wang et al., §§5–6](https://eprint.iacr.org/2022/1601.pdf#page=19) discuss the distinction between choosing among related targets and solving a random instance. Their examples at other parameters do not determine our solver's cost.

## A distribution check independent of those estimates

Fix **any** public $b$. Even allowing all possible labels and all challenges, the target $t$ lies in the set

$$
S_b=\{\alpha w-bc:w\in\{0,\ldots,15\}^{1536},\ c\in B_{49}\}.
$$

Writing $D=2^{49}\binom{256}{49}$, there are at most $16^{1536}D$ elements of $S_b$. The digest contributes no additional values once $w,c$ are fixed. By [TargetSupport.lean](../proofs/TargetSupport.lean), for a uniform independent target $U$,

$$
\Pr[U\in S_b]\le \frac{16^{1536}D}{8380417^{1536}} < 2^{-28956}.
$$

Every target formed as above belongs to $S_b$. Consequently the two joint distributions retaining $b$ have statistical distance greater than $1-2^{-28956}$ whenever a target is formed. This is a support argument, with no claim of efficient membership testing. It rules out just replacing the target by an independent uniform value while retaining the public column. It does not rule out a computational reduction that changes the instance, hides data or uses a different argument. In particular it says nothing about the marginal distribution after discarding $b$.

## Every challenge has many answers

One might hope that very few oracle replies admit a short witness. In this model we can disprove that explanation of hardness. The following results use exact counts and the actual polynomial judge.

**For all but a fraction below $2^{-64}$ of uniform $A$, simultaneously for every $b$, every input $(\mu,w)$ and every challenge $c$, there are more than $2^{18893}$ distinct admissible witnesses.** They even satisfy $\|z\|_\infty\le524091$. This is an existence theorem. A witness has none of the additional obligations to encode a recoverable frame or supply valid hints.

### Why one exceptional set suffices

Take $W=524092$, $U=724482$, $N=W^{1280}U^{1536}$ and $G=q^{1536}$. Count the $N$ pairs $(z,u)$ in the one-sided integer boxes $[0,W)^{1280}\times[0,U)^{1536}$ by their syndrome $Az+u$. Write $n_A(y)$ for the count at $y$ and set

$$
C_A=\sum_y n_A(y)^2,\qquad K_A(t)=\sum_y n_A(y)n_A(y+t).
$$

For a fixed set of $d$ common zero frequencies of the five transformed differences $z-z'$, the [mask rank proof](../proofs/MaskRank.lean) bounds the fraction of such pairs by $W^{-5d}$. For a fixed pair with exactly that zero set, put $h=256-d$. Among independent draws of $A,u,u'$, the fraction giving the same syndrome is at most $q^{-6h}U^{-6d}$.

To see the second bound, retain $7680-6h$ matrix entries, all of $u'$ and $6h$ selected entries of $u$. At these coordinates equality of syndromes fixes the image difference. The [matrix rank proof](../proofs/MatrixRank.lean) then determines all of $A$. The remaining coordinates of $u$ are forced because $U\le q$. Counting the retained data and summing over the possible zero sets gives [the following bound](../proofs/SyndromeCounts.lean).

$$
1\le\mathbb E_A[GC_A/N^2]\le
\left(1+\frac{q^6}{W^5 U^6}\right)^{256}<1+2^{-65}.
$$

For each $A$, Cauchy–Schwarz gives $GC_A\ge N^2$. Applying it again to $n_A(y)+n_A(y+t)$ gives $G(C_A+K_A(t))\ge2N^2$ for **every** shift $t$. Markov's inequality applied to the nonnegative excess $GC_A/N^2-1$ puts fewer than $2^{-64}$ of matrices at or above $GC_A=3N^2/2$. For all remaining matrices,

$$
K_A(t)>\frac{N^2}{2G}>2^{18893}N.
$$

No union bound over targets is needed. For each $t$, averaging over the first draw leaves more than $2^{18893}$ possible second draws for some fixed first draw. Subtraction from this fixed draw is injective. Ordering the difference to give $t$ bounds its two components by $W-1$ and $U-1$. Taking $t=\alpha w-bc$ gives the [distinct witnesses](../proofs/DenseWitnesses.lean). Lean also checks the [overlap inequality](../proofs/CoverageCounts.lean) and the [numerical tail bound](../proofs/Coverage.lean).

### Why a query budget cannot settle this

[QueryLimit.lean](../proofs/QueryLimit.lean) proves a limitation in the existing classical oracle interface. On the same good matrices, for each public column and fixed input there exists a plan making one seed read and one expansion that attains the full score for **every** direct oracle. The plan is fixed before the oracle. Its continuation uses mathematical choice of a witness for each possible reply. The interface charges no cost for representing or evaluating this function.

This rules out a bound below $1-2^{-64}$ based solely on query counts for the general polynomial game with at least those calls. It gives no efficient procedure, no conclusion about plans that arise specifically from the forgery reduction, and no signature. The direct reduction remains valid. Its hardness premise must restrict computation or exploit additional properties of the reduced solver.

## A concrete bound when responses come from a prior list

There is a positive result if we restrict **when** the solver chooses $z$. At each first query to a label, let the solver specify a list of possible $z$ vectors before it gets the fresh reply. The input and list may depend on the public instance, private randomness and the entire preceding transcript. The solver can choose among those vectors later and can choose $u$ after seeing the reply. A win must refer to the original list for that label. Repeated reads do not generate a new opportunity to specify a list.

If these lists contain at most $L$ entries in total along any run, counting multiplicities, then in the classical uniform experiment

$$
\Pr[\text{success}]\le L/D + 2^{-1515}.
$$

| Total entries $L$ | Upper bound on success |
| ---: | ---: |
| $2^{64}$ | $2^{-161}$ |
| $2^{128}$ | $2^{-97}$ |
| $2^{223}$ | $1/4$ |

The following argument explains why letting $u$ depend on the reply does not invalidate the bound.

1. Suppose two distinct replies $c,c'$ admit witnesses with the same input and the same $z$. Subtraction gives $b(c-c')=u'-u$ modulo $q$. Every centered coefficient of that product is in $[-1448962,1448962]$, a set of $2897925$ values. This condition no longer mentions $A,w,z$.
2. The integer coefficient vector of $c-c'$ is nonzero and has Euclidean norm at most $2\sqrt{49}=14$. The ring splits into 256 linear factors over the field. Since $14^{256}<q^{43}$, [Ngoc Khanh Nguyen, Lemma 3.2](https://fileserver-az.core.ac.uk/download/579864298.pdf#page=8) bounds the number $d$ of zero frequencies by 42. In this case the argument also follows from the integer matrix of multiplication by $c-c'$. Its determinant is nonzero since $X^{256}+1$ is irreducible over the rationals. Its columns are signed rotations, so Hadamard's bound gives magnitude at most $14^{256}$. Nullity $d$ modulo $q$ implies divisibility by $q^d$ by Smith normal form.
3. For this pair, store the $d$ unconstrained transformed entries of each row of $b$ and the high $256-d$ coefficients of its product. The zero evaluations and high coefficients determine the product by interpolation. Division at the remaining frequencies recovers the other entries of $b$. Thus for uniform $b$ the fraction satisfying the necessary condition is at most $(2897925/q)^{6(256-d)}$. This counts the ring distribution directly.
4. A union bound over fewer than $2^{452}$ ordered pairs costs less than $2^{-1515}$, charged **once** for the public column. Outside this event, every fixed input and $z$ can fit at most one reply. The fraction of replies covered by a list of length $l$ is at most $l/D$.
5. Condition on a good public column and the history immediately before a fresh reply. This reply remains uniform. Sum the conditional bounds over first reads, padding with zero-length lists after termination, and take expectations. The sum of the list lengths on each path is at most $L$. Add the exceptional-column probability.

[ChallengeRank.lean](../proofs/ChallengeRank.lean) and [ResponseLists.lean](../proofs/ResponseLists.lean) verify the subtraction, projection count, union over pairs **conditional on** the explicit hypothesis `FewZeros`, single-list count and numerical budgets. [ResponseTrees.lean](../proofs/ResponseTrees.lean) proves the adaptive sum and averages over the public column for a tree of fresh independent replies. It counts a hit as soon as any listed response fits. This upper bounds actual success for a solver obeying the list rule. The number-theoretic lemma remains external. There is no translation of unrestricted plans to short lists. [The independent checks](../tests/proof_checks.py) include small split rings with rank loss.

## Decision for the 128-bit claim

The two results are compatible. A single reply can have many witnesses even when the possible $z$ vectors for different replies are disjoint. A program that sees $c$ first can have a large range of outputs while doing little work on any one input. The direct game permits that dependence. Neither the work cap nor the query cap implies a short prior list.

Keep the direct theorem conditional. A convincing next result would control how often a **computationally bounded** strategy can produce a suitable $z$ after seeing the reply. It must cover the public column, adaptive grid labels and any preprocessing, or justify a restriction specific to the compiled solver. The work test still needs the separate Module-LWE bound and reduction costs. No security level for LatticePost or its implementation follows from these counts.
