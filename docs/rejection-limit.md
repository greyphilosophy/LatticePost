# Can a wider payload keep the same sampling proof?

**The current interval sampler is optimal for one precise requirement.** If one mask draw must give the same accepted response distribution and the same rejection probability for every shift in the full box, reshaping or correlating the draws cannot improve its acceptance rate. This requirement is sufficient for a step of our proof. We have no theorem that unforgeability requires it.

There is also a limit if we use the actual convolution structure of the shifts, allow small statistical errors, and keep a uniform target. That second result has different assumptions. These results and the nonuniform analysis in §4 concern the interval check in the [independent-challenge experiment](security-proof.md#3-exact-simulation-of-an-independent-challenge-attempt), before residual and hint checks. The real signer's hash depends on its mask.

## The size gap

Galteland and Gjøsteen [§2.2.2 and Table 4](https://eprint.iacr.org/2019/574) report 11,559 bits of public channel bandwidth for an older Dilithium parameter set. That counts auxiliary data in a signature on another message. Their high-digit example keeps the mask inside a smaller interval so a shift preserves the symbol. This ensures decodability. The region reached inside the symbol interval can still change with the shift.

To compare sizes, consider 512 equal choices per coefficient in our model. With $n=1280$ coefficients this would carry 11,520 bits, or 1,440 bytes. Each response interval could have width $W=\lfloor 1048183/512\rfloor=2047$. All results below refer to this hypothetical design or the specified LatticePost profiles. They give no verdict on the security of the 2019 proposal.

| Requirement for the interval check | 1,440-byte example |
| --- | ---: |
| Exact common output and pass rate for every bounded shift, any target within the selected box | Pass probability below $2^{-323}$ per draw |
| Uniform target, exact common pass rate, shifts from a random expanded secret and a fixed valid challenge | Pass probability below $1/76000$ per draw |
| Same uniform target with mean total variation error $\varepsilon$ | Actual mean pass probability at most $1/76000+3\varepsilon$ |

The last two rows are upper bounds, with no claim they are attainable. Even the second bound gives less than 0.68% probability of reaching the remaining checks at least once in 512 attempts. This uses a union bound on a fixed request and fresh draws in the independent experiment. It requires no independence between the outcomes under the reused key.

## 1. Optimality when all bounded shifts must be covered

Fix a message. Translate the chosen output box to $B=\{0,\ldots,W-1\}^n$. Draw a single mask from a law independent of the shift. Keep its shifted value or reject. The decision may use the whole draw, the shift and extra coins. Require the same accepted **subdistribution** $P$ on $B$ for every $d\in[-\beta,\beta]^n$ of integers. Its total mass is the pass probability. This includes the requirement that retries have the same probability. The coordinates of the proposal and the output can each be correlated.

Set $b=2\beta$. In proposal coordinates shifted up by $\beta$, output $i$ can come from $j=i+\beta-d$. For every vector pair with $i_k\le j_k\le i_k+b$ coordinatewise, some allowed shift maps $j$ to $i$. Thus the common proposal mass $Q(j)$ must be at least $P(i)$. Probability outside the expanded box can only reduce the usable mass.

In one dimension, choose a target index $t$. List every output index in order with $b$ extra copies of $t$. Each of the $W+b$ list positions can produce its listed output for some allowed shift. The pointwise inequalities therefore give

$$
\sum_j Q(j)\ \ge\ \sum_i P(i)+ bP(t).
$$

Sum over $t$ and repeat one coordinate at a time on the slices of the two arrays. Equivalently, apply the lower-dimensional result to every admissible pair of first indices, then the one-dimensional inequality to their scaled slice masses. This yields

$$
(W+b)^n \sum_{i\in B}P(i)
\ \le\ W^n \sum_{j\in\{0,\ldots,W+b-1\}^n} Q(j)
\ \le\ W^n .
$$

Uniform proposals on the expanded box with acceptance precisely on $B$ attain equality. For a fixed shift each valid output has one equally likely source. With $\beta=196$ the optimum at width 2047 is $(2047/2439)^{1280}\approx 3.98\cdot10^{-98}$.

[GateLimit.lean](../proofs/GateLimit.lean) proves the finite sum inequality from pointwise domination using common-denominator counts. It also checks the constant arrays and the strict numerical bound. The interpretation of the indices as proposal and output coordinates is given above. The proof does not assume every simultaneous extremal shift can arise from a real challenge.

## 2. What if we only require typical shifts?

Now fix an independent challenge $c$ with exactly 49 signed nonzeros. Use a uniform expanded secret $s=s_1$ with independent coefficients in $[-4,4]$, and shift $d_s=cs$. Fix the payload box independently of $s$. The proposal law $Q$ must be the same across these secrets, as in our interval sampler. The following calculation would need revision for proposals derived from key-dependent public information.

The ideal interval check returns a uniform point of $B$ with probability $p$ and a failure symbol otherwise. Let $\varepsilon$ be the **average over secrets of the total variation distance** between the real interval check at that fixed shift and this ideal check, including failure. Averaging the output distributions before measuring distance would give a different guarantee.

### Overlap bounds the acceptance rate

Write $B_s=B-d_s$ in mask coordinates, $M=|B|$, $g(y)=\Pr_s[y\in B_s]$. For independent secrets $s,s'$ define

$$
R=\mathbb E_{s,s'}\frac{|B_s\cap B_{s'}|}{M}
=\frac1M\sum_y g(y)^2.
$$

For each secret, the ideal check asks for mass $a=p/M$ at every mask in $B_s$. Any actual check can supply at most $Q(y)$ from mask $y$. The total of the positive shortfalls is bounded by total variation, hence $\sum_y g(y)(a-Q(y))_+\le\varepsilon$. By Cauchy–Schwarz,

$$
p-\varepsilon\le\sum_y g(y)\min(a,Q(y))
\le\sqrt{MR\,a}=\sqrt{Rp}\le(R+p)/2.
$$

Here $\sum_y\min(a,Q(y))^2\le a\sum_y Q(y)=a$. Therefore $p\le R+2\varepsilon$. The actual mean pass probability differs from $p$ by at most $\varepsilon$. A discrepant interval check need not give a discrepancy of the same size in final signatures since later checks may discard outputs.

[OverlapLimit.lean](../proofs/OverlapLimit.lean) proves the finite inequality for an upper bound $R\le 1/D$ by the equivalent pointwise double-product inequality. Its inputs are coverage multiplicities $m(y)=K g(y)$ for $K$ equally likely secrets, proposal counts, and the volume and overlap bounds. The translation to total variation and the following estimate of $R$ are pen-and-paper steps.

### Bounding overlap without treating the output coefficients as independent

In the [expanded model](security-proof.md#1-model-and-security-games), each coordinate of $c(s-s')$ is distributed as a sum $X$ of 98 independent uniform integers in $[-4,4]$. The signs in the negacyclic product preserve this symmetric distribution. Each of the underlying independent secret coefficients occurs in exactly 49 output coordinates. Thus the intersection fraction is a product of 1,280 dependent factors $f(x)=(1-|x|/W)_+$.

Apply [Finner's inequality](https://doi.org/10.1214/aop/1176989534) with exponent 49 for each factor. In this case one can also integrate out one independent variable at a time, applying Hölder to at most 49 factors at each step, padding with ones. The resulting bound is

$$
R\le \big(\mathbb E f(X)^{49}\big)^{1280/49}.
$$

At $W=2047$ the right side is approximately $0.000013076$, below $1/76000$. The test suite computes the integer coefficients of $(1+x+\cdots+x^8)^{98}$ and clears the 49th root to check this comparison exactly. The bound holds for any fixed weight-49 challenge, so it also holds after averaging over independently drawn challenges. This is a calculation for a fixed payload and fresh challenge. It does not assume the secret remains uniform after conditioning on an adaptive transcript.

## 3. A small relaxation that can be quantified

We can give up exactness without immediately losing the simulation argument. As a thought experiment, shrink the mask expansion from 196 to 195 on each side for the original 160- and 320-byte profiles. Keep all response bounds, challenge parameters and postchecks unchanged. Every implemented recovery profile retains the full 196-unit expansion.

In the independent-challenge game compare this draw to a simulator returning uniform responses at gate rate $p_{195}=(W/(W+390))^{1280}$. Every feasible output still has its prescribed mass. For a coefficient with shift magnitude 196, however, one boundary point is missing. For every other shift no point is missing. Couple by rejecting the missing outputs in the real gate. For any fixed signed weight-49 challenge the probability over the expanded key of an extremal shift in a given coordinate is $2/9^{49}$, since all 49 terms must align at an endpoint. A union bound gives mean discrepancy per attempt at most

$$
p_{195}\,\frac{1280\cdot 2}{W\,9^{49}} .
$$

The shared postchecks and success-only oracle writes cannot increase this coupling error. For adaptive requests, pre-draw independent seeds for all potential attempt slots. For each fixed key and seed the missing fraction is bounded by the number of extremal coordinates times the larger of $p_{195}/W$ across profiles. The bound does not depend on the selected message or whether the slot is reached. Sum it unconditionally over slots before averaging over setup. This avoids resampling the key or assuming a uniform posterior.

For illustration, at most $2^{24}$ requests with 512 attempts each give an extra simulation term below $2^{-131}$. At the larger $2^{64}$ request budget used in the [security assessment](security-budget.md) this estimate is too loose to certify $2^{-128}$. The [§4 point-mass expression](security-proof.md#4-a-point-mass-bound-uniform-over-messages) stays below $2^{-2303}$ with minimum proposal width 262435. These are local bounds for a hypothetical change to the two original profiles. Extending the complete reduction and Lean development to it remains open.

At 320 bytes the ideal gate rate gains less than 1% relative to the original. At 1,440 bytes it remains below $2^{-322}$. This particular relaxation has little practical value.

## 4. Can a centered nonuniform distribution rescue 1,440 bytes?

Here is a separate **paper bound** for a class of candidate samplers in the independent-challenge experiment. It uses a different test from §2. It covers a smooth example that puts more mass near the center and vanishes at the outer boundary of its continuous extension. The JavaScript signer does not use these laws.

Fix a request, a weight-49 challenge, a uniform expanded secret and $W=2047$. Center each chosen interval at zero. Assume the following.

* Before rejection, the signs of the centered proposal coordinates are independent fair coins for each secret, using independent fair tie breaks at zero. Independent symmetric proposals satisfy this condition.
* The check can keep the additive response $z=y+d$ or reject. The ideal check passes with a common probability $p$. Given that it passes, the centered outputs $Z_i$ are independent, symmetric about zero and have probability masses nonincreasing with distance from zero on $[-1023,1023]$.
* As in §2, let $\varepsilon$ bound the mean total variation error over secrets, including the rejection outcome. For a concrete sensitivity check take $\varepsilon\le 2^{-128}$ per attempt. This is an illustrative accuracy requirement. It does not establish 128-bit security.

Consider a mathematical test on an accepted response and its fixed shift. Count how often $y_i=z_i-d_i$ has the sign opposite to $d_i$. Use a fresh fair bit if either value is zero. Before rejection the probability of at least $k=860$ such positions is

$$
B=2^{-1280}\sum_{j=860}^{1280}\binom{1280}{j}>2^{-116}.
$$

Rejecting can only remove successes of this test. It is used to compare conditional distributions in the proof. A verifier does not need to know the shift.

For the ideal law and fixed $t=|d_i|>0$, the probability of the favorable sign is $(1+x_i)/2$, where $x_i=\Pr(|Z_i|<t)+\Pr(Z_i=t)$. These are the $2t$ most central point masses counting one of the tied endpoints. Their sum is at least $2t/W$. At $t=0$ use $x_i=0$. More generally, put $u_i=2a|d_i|/W$ with $a=1$ for the whole class or any larger factor certified to satisfy $u_i\le x_i$. By independence given the shift, reducing each bias to $u_i$ can only decrease this tail probability.

Fix a particular pattern of $j\ge k$ favorable signs in the reduced experiment. Its probability divided by its fair probability is the product of $1+u_i$ at favorable positions and $1-u_i$ elsewhere. Average over secrets. The shifts can be correlated. Jensen's inequality for the exponential bounds the mean product below by the exponential of the sum of the mean logarithms. Each marginal has the same law $U=2a|X|/W$, where $X$ is a sum of 49 independent uniform draws from $[-4,4]$. For $h=2a\cdot196/W<1$, use $\log(1+u)\ge u-u^2/2$ and $\log(1-u)\ge -u-u^2/(2(1-h))$ on $[0,h]$. The lowest bound occurs at $j=k$, giving

$$
L=(2k-1280)\mathbb E U-\tfrac12\left(k+\frac{1280-k}{1-h}\right)\mathbb E U^2.
$$

Sum over these patterns. The ideal joint probability of passing and meeting the threshold, averaged over keys, is at least $p B\exp(L)$. The actual joint probability is at most $B$. Therefore $p\le(1+\varepsilon/B)\exp(-L)$, and the actual mean pass rate is at most $p+\varepsilon$.

| Ideal per-coordinate law | $a$ | Lower bound on $\exp(L)$ | Mean pass rate below | Chance of any interval pass in 512 attempts below |
| --- | ---: | ---: | ---: | ---: |
| Symmetric and nonincreasing away from zero | 1 | 398 | 1/397 | 73% |
| $(1+\cos(\pi j/1024))/2048$ at integer $j$ | 7/4 | 25,000 | 1/24,990 | 2.1% |

For the second row, summing over a full cosine period gives total mass one because the omitted point has weight zero. At distances through 196, $\cos v\ge1-v^2/2$ and $\pi<22/7$ suffice for the stated factor. The [arithmetic checks](../tests/rejection_limit.py) use exact convolution counts and a positive Taylor partial sum through degree 40 for $\exp(L)$. They also check the tie convention on small distributions.

The bounds apply uniformly in the independent challenge. For fixed key and message, gate attempts with fresh independent draws are identically distributed and independent. If their pass probability is $r$, the probability of any gate pass is $1-(1-r)^{512}$. Concavity gives the displayed upper bounds after averaging over keys. Other checks can only lower the chance of a completed signature in this experiment.

These bounds rule out reliable recovery at this size under the listed conditions. The argument does not cover dependent target coordinates, arbitrary proposal signs, other accuracy requirements or direct simulation of the final transcript. It is separate from the Lean results.

## 5. What remains possible?

A different proof could consider dependent target coordinates under structured shifts, or simulate final transcripts directly. It must account for the mask-dependent hash, multiple signatures, observable retries and the remaining checks. A useful first test is to exhibit an efficient simulator and a concrete bound on its error across repeated requests. Recovering the high digits alone does not supply either.

[Devevey, Fawzi, Passelègue and Stehlé](https://eprint.iacr.org/2022/1249) study imperfect rejection, Rényi divergence and bounded runtime for Lyubashevsky-style signatures. [Gärtner](https://eprint.iacr.org/2024/2052) changes the construction to support iterative rejection. These are precedents for changing the proof or the scheme. Neither analysis establishes security for the LatticePost signer or a public high-digit variant.

Run `sh proofs/check.sh` and `python tests/rejection_limit.py` at the repository root. The tests cover exact arithmetic, small exhaustive arrays and a small negacyclic example. They cannot certify the security of a modified signer.
