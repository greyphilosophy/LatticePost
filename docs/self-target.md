# What supports the SelfTargetMSIS assumption?

**No 128-bit work bound follows from the evidence reviewed here.** The direct reduction [in §7.1](security-proof.md#71-direct-polynomial-oracle) is a classical probability theorem. Its largest unresolved term concerns a solver that can choose its oracle input. This note separates that question from two easier calculations.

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
