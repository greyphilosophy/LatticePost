# Which ML-DSA security assumptions carry over?

**The two extra lattice problems in the ordinary-verification comparison match published Dilithium problems at the ML-DSA-65 parameters.** The published estimates and NIST security category do not give the numerical bounds this reduction requires. Each underlying game can be stated separately. None of the three challengers needs to implement LatticePost.

For a single key across all 33 profiles, a **50%** chance of producing any new valid packet implies that at least one of the following quantities reaches $1/8-2^{-41}$, just under **12.5%**.

- The success probability of an ordinary public-key forgery with no signing requests.
- The advantage of a decision algorithm given a Module-LWE instance.
- The success probability of a systematic Module-SIS solver given a uniform matrix.

This is [`oneLarge`](../proofs/BaselineComparison.lean). It follows from the [strong comparison](strong-comparison.md) under the ideal digest estimate and work reservation below. The threshold concerns **one of three** quantities. A bound for ordinary ML-DSA alone cannot exclude the other two branches. The converse implication is also unproved.

## What matches the published problems?

The reference points are [FIPS 204, §§3–4 and Algorithms 3, 8 and 29](https://doi.org/10.6028/NIST.FIPS.204) and the [Dilithium round-three specification, §§6.1–6.3, equations (6)–(8)](https://pq-crystals.org/dilithium/data/dilithium-specification-round3.pdf#page=23). The latter gives the definitions of the lattice games. Its security analysis makes its own idealizations. We use the definitions and parameters independently of the numerical estimates.

| Quantity | External input and score | Finding |
| --- | --- | --- |
| $O$ | Encoded public key, public matrix expansion and independent ideal function access. Submit an explicit message and separate signature to the empty-context byte verifier. | This models the zero-signing-query case of ordinary forgery. The message is a legal framed byte string. Ordinary verification does no message recovery. Coverage by a broader guarantee requires matching key generation, verifier, hash access and costs. |
| $D$ | A uniform matrix $A$ and a full column $t$. Return one bit. Measure the absolute difference of acceptance probabilities between $t=As_1+s_2$ and independent uniform $t$. | Exact match to the decisional Module-LWE input law and advantage in §6.1. This is the one-run comparison term $D_1$. |
| $S$ | A uniform $A$. Output a nonzero pair $(u,z)$ with $u+Az=0$ and infinity norm at most 1,048,184. | Exact match to the systematic Module-SIS judge of §6.1 at the strong-unforgeability radius in equation (8). This client actually achieves a slightly smaller coefficient bound. |

The ring is $\mathbb Z_{8380417}[X]/(X^{256}+1)$. The matrix has six rows and five columns. The five secret and six error polynomials have independent uniform coefficients in $[-4,4]$. Thus the key distribution uses 1,280 secret and 1,536 error coefficients. The full column in the decision game matters. Ordinary public keys disclose only the rounded column and matrix seed.

[BaselineInputs](../proofs/BaselineInputs.lean) proves that the matrix transform is a permutation of the uniform sample space and that joining independent secret and error draws recovers the original witness law. [BaselineRelations](../proofs/BaselineRelations.lean) checks the public equation and the systematic zero condition at all 256 roots. An implementation given coefficients must pay to transform them if it uses NTT coordinates. Equality in distribution gives no free conversion.

### What can the clients see?

[BaselineDecision](../proofs/BaselineDecision.lean) converts each of the two decision tests into a program with private randomness, gates, measurements and one output bit. The comparison branch that accepts a failed verification also accepts an abort or filtered output. Omitting those outcomes would change the advantage. The proof preserves the exact score. The [matrix client](../proofs/StrongPlayer.lean) similarly takes only $A$. Neither lattice challenger supplies a key, a signing service or a random oracle.

The lattice programs can sample large tables internally. The formal distribution permits this. A claim about bounded computation requires an implementation of those draws and all consistent accesses within the budget. Treating a whole table as a unit-cost coin would change the computational assumption.

[BaselineOrdinary](../proofs/BaselineOrdinary.lean) separates the ordinary verifier's actual key setup from the reader's private simulation. The reader gets no short vectors, genuine low digits, setup tables or auxiliary sample index. Its access to the original challenge is through queries. The other ideal functions are mathematical parameters. A realization must enforce the allowed oracle access and charge for it.

### Does successful key generation bias the comparison?

For the constructed reader, conditioning on successful bounded setup leaves $O$ **exactly unchanged**. Let $G$ mean that 30 matrix buffers and 11 short-polynomial buffers all fill at the selected seeds. The [setup proof](../proofs/BaselineSetup.lean) preserves every acceptance bit while exchanging sampled coefficients. Its [probability bound](../proofs/BaselineReady.lean) gives

$$
1-\Pr[G]\le30\cdot2^{-582}+11\cdot2^{-280},\qquad
\Pr[\text{ordinary win}\land G]=\Pr[G]\,O.
$$

Lean proves $\Pr[G]>0$ and the conditional score identity. This is specific to the constructed reader and ideal sampler. It does not justify conditioning on successful **signing**, hiding retry counts or ignoring failed key generations in an implementation.

## The work needed for the comparison

Let $W$ cover the strategy's local work, $r$ its outside raw queries and $T$ its classical signing attempts, including failures. Reserve $A_0=W+2^{22}r+2^{26}T\le2^{128}$ on all paths. Assume the structured [digest bound](conditional-128.md) $4096(2r+T+2)^3/2^{512}$. Then [`comparison` and `covered`](../proofs/BaselineComparison.lean) give

$$
P_{\rm strong}\le O+2D+S+2^{-39}.
$$

The last term includes the digest, signing simulation and hidden setup losses. It is an upper bound on those errors at this workload. It is not a forgery probability estimate. A sufficient example is $O,D,S\le1/9$ each at the required costs. All three bounds remain hypotheses.

The [indexed prices](resource-bounds.md) give one ordinary run and the one-run decision test the same reservation $C$. The matrix run uses $M$. In each case include preparation, access to private and public data, local computation and output.

$$
\begin{aligned}
K &= 2^{26}+2^{27}+2^{24},\\
C &= A_0 + K +3976r +(2^{20}+32)T,\\
M &= A_0 + K +3976r +(2^{20}+1024)T.
\end{aligned}
$$

The scheduled charges $C$ and $M$ each fit under $B=2^{128}+2^{122}+2^{113}$. A model with different prices or memory restrictions needs its own calculation.

### What the work theorem takes as input

In [BaselineComparison](../proofs/BaselineComparison.lean), `comparison` bounds LatticePost forgery success in terms of the scores of three mathematical programs. The numerical cap on $W$ does not by itself say how many gates a program uses. To apply `covered` to actual computation one must supply all of the following.

1. A machine model that charges for the strategy's work and the three programs' inputs, setup, memory and private random functions, including coherent access.
2. Evidence that the programs can run in this model at the quoted costs (`realizable`).
3. Upper bounds on the scores of **all** eligible programs through $B$ (`secure`), as well as the stated ideal digest estimate.

For example, a program can draw a whole random table in the probability model. Showing how to answer a sequence of consistent queries within a particular space and time allowance is a separate obligation. The [input-read bounds](input-queries.md) leave local computation unrestricted once the entire column is known.

### A comparison using cost divided by success

Suppose each game satisfies a common bound through $B$. For **every** permitted client with charged work $c$, its success probability, or absolute decision advantage, is at most $c/L$. This is a stronger premise than merely bounding success at one cost. The [time-to-success proof](../proofs/BaselineMargin.lean) gives

$$
P_{\rm strong}\le (3C+M)/L+2^{-39}.
$$

The coefficient three counts ordinary success once and the decision advantage twice. The decision client itself runs once. This weighted sum compares risk across games. It is not the running time of one combined algorithm.

| Hypothetical common $L$ | LatticePost work reservation for which the proof gives success below one half |
| --- | --- |
| $8B$, about $2^{131.0224}$ | $2^{128}$ |
| $2^{128}$ | $63\cdot2^{119}$, about $2^{124.9773}$ |

**These are sufficient thresholds under the assumed rate law.** In the first row, the factor four is the sum of the weights in $O+2D+S$. A further factor two converts a cost-to-success ratio into a half-success target. Even for a single game satisfying $p\le c/L$, a half-success target alone requires $c<L/2$ to guarantee $p<1/2$ from that inequality. The small remaining factor $B/2^{128}$ comes from the chosen prices.

Subtracting 128 from 131.0224 compares a hypothetical ratio with a work budget. It cannot tell us how many security bits separate LatticePost and ML-DSA-65. The second row gives no evidence of a successful forgery at a higher cost.

## Where the published results stop

1. **Security category.** FIPS 204 §4 gives ML-DSA-65 Category 3 by reference to a benchmark. It supplies no bound of the form $c/L$ for all three clients in this abstract machine. The estimates in the Dilithium specification §6.3 discuss particular cost models. Turning them into universal bounds on success would add a hypothesis.
2. **Alternative lattice-only comparison.** [`alternative`](../proofs/BaselineComparison.lean) matches the other decision test as well. Its [remaining target](quantum-hardness.md) exposes a 48-byte seed and shared expansion. The polynomial-valued random oracle of the published SelfTargetMSIS game does not provide that interface. The parameter condition of [Jackson, Miller and Wang, Theorem 2](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=956883#page=8) also fails at the required radius. The ordinary-verifier comparison avoids this substitution entirely.
3. **Implementation.** The theorem covers one ideal key, coherent hash queries and classical signing attempts with generic rejections. It excludes leakage, faults, cross-protocol key use and concrete SHAKE or mask-generator guarantees. It makes no claim of FIPS conformance for a modified signer. See the [production assessment](production.md).

The most useful evidence to obtain next is a costed implementation or proof for the clients' private random-function access. Without it, a resource bound for a conventional algorithm cannot automatically be applied to these exact mathematical clients.

Run `sh proofs/check.sh --wire` for the full Lean and interoperability checks. Run `python3 tests/baseline.py` for independent checks of the input layout, polynomial representation, decision bits, conditioning and arithmetic.
