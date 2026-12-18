# Counting hints when coefficients share input digits

The [completion calculation](completion.md#counting-the-remaining-checks)
retains a subset of the possible public columns and residuals. Within
that subset, fixing the high labels leaves independent uniform low digits
for the two vectors. Fix any valid challenge with distinct positions.

The signer can still stop at two checks. An adjustment can be too large,
or the number of changed high digits can exceed the hint limit. Lean
bounds their combined failure probability for every choice of the labels
and challenge.

| Conditional pass fraction | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Using the mean alone | 21.6% | 30.7% |
| Using the mean and variance | 67.0% | 81.6% |
| After charging for discarded cells | 28.7% | 25.7% |
| After also allowing for rank loss | **28.6%** | **25.6%** |

Every entry is a lower bound. The last row multiplies the probability
of passing the interval check. It still averages over the expanded setup.
The signer and its rejection rules are unchanged.

## How much variation can the adjustments have?

Write $V_i$ for adjustment $i$, $A_i=|V_i|$ and $S=\sum_i A_i$.
Each $V_i$ is a signed sum of $\tau$ independent low digits with values
in $[-4095,4096]$. A sign change corresponds to reflecting a digit and
changing the constant offset. For every sign pattern, use the bounds
$m_0\le\mathbb E A_i\le M$ and $\operatorname{Var}(A_i)\le v$ below.

| Quantity | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Coordinates $N$ | 1,024 | 1,536 |
| Nonzero shifts $\tau$ | 39 | 49 |
| Lower mean $m_0$ | 11,779 | 13,197 |
| Upper mean $M$ | 11,799 | 13,222 |
| Variance limit $v$ | 79,359,344 | 99,867,649 |
| Per-coordinate upper bound on $\Pr(A_i\ge\gamma)$ | $10^{-11}$ | 0 |

[MagnitudeLower](../proofs/MagnitudeLower.lean) pairs each word sum with
its reflection. The two shortfalls give a lower bound on the absolute
moment. [SquareWords](../proofs/SquareWords.lean) and
[AbsoluteVariance](../proofs/AbsoluteVariance.lean) compute the second
moment. Together these imply

$$
\operatorname{Var}(A_i)
\le \frac{\tau(8192^2-1)}{12}+\frac{\tau^2}{4}-m_0^2
\le v.
$$

Different adjustments share input digits. Each input digit occurs at
most once per shift in its row, so it affects at most $\tau$ outputs.
[Overlap](../proofs/Overlap.lean) and [RowVariance](../proofs/RowVariance.lean)
check this for both layouts. [ReadVariance](../proofs/ReadVariance.lean)
averages out one independent input at a time. At each step the square
of the sum of the affected changes is at most $\tau$ times the sum of
their squares. Summing the variance contributions yields

$$
\operatorname{Var}(S)\le \tau\sum_i\operatorname{Var}(A_i)\le\tau Nv.
$$

## From adjustments to the number of hints

Condition on all adjustments. At coordinate $i$, let $c_i$ be the number
of the $L$ retained residual digits that change its high digit. Let $H_i$
indicate that the chosen digit changes it. The cell calculation gives
$c_i\le A_i$. The residual digits are conditionally independent, so
$Y_i=LH_i-c_i$ has conditional mean zero and conditional variance
$c_i(L-c_i)\le L A_i$. Define

$$
T=S+\sum_i Y_i.
$$

Then $T\ge L\sum_i H_i$. The centered terms have zero covariance with
$S$ and each other. [HintNoise](../proofs/HintNoise.lean),
[JointSpread](../proofs/JointSpread.lean) and
[HintTail](../proofs/HintTail.lean) give

$$
\mathbb E T\le NM,\qquad
\operatorname{Var}(T)\le J=\tau Nv+LNM.
$$

The first disallowed hint weight is $h=\omega+1$. Write
$\Delta=Lh-NM>0$. If the weight reaches $h$, then for every shift
$s\ge0$ the centered square $(T-\mathbb E T+s)^2$ is at least
$(\Delta+s)^2$. Taking expectations gives a one-sided bound.
[OneSided](../proofs/OneSided.lean) clears the denominators so Lean
can check the calculation with integers.

| Quantity | Mode 44 | Mode 65 |
| --- | ---: | ---: |
| Retained digits $L$ | 190,307 | 523,383 |
| First disallowed weight $h$ | 81 | 56 |
| Gap $\Delta$ | 3,332,691 | 9,000,456 |
| Variance limit $J$ | 5,468,617,430,016 | 18,145,819,894,272 |
| Chosen shift $s=\lfloor J/\Delta\rfloor$ | 1,640,901 | 2,016,100 |

An out-of-range adjustment fails even if the weight is small.
[HintMargin](../proofs/HintMargin.lean) charges this event separately.
For a common per-coordinate tail bound $P$ the pass probability is at least

$$
1-NP-\frac{J+s^2}{(\Delta+s)^2}.
$$

[StrongerPost](../proofs/StrongerPost.lean) checks 670 and 816 per
thousand. [UniformCells](../proofs/UniformCells.lean) includes the cost
of the retained cells. [RankLoss](../proofs/RankLoss.lean) then applies
the rank allowance. The result concerns a fixed payload in the stated
sampling model. It gives no lower bound for a particular deployed key.
