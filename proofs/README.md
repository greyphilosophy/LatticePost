# What Lean checks

Run `sh proofs/check.sh` from the repository root with Lean 4.22.0 on your path, or use Elan with the pinned [toolchain](lean-toolchain). Only Lean's standard library is needed. The script treats warnings as errors and prints the axiom dependencies of the named results.

These proofs model selected steps in the [research draft](../docs/security-proof.md). A theorem about an intermediate experiment applies to that experiment under its hypotheses. The correspondence to the JavaScript code remains open.

## Sampling and recovery

[LatticePost.lean](LatticePost.lean) uses integer bounds and bijections of finite sets of draws. Lean does not enumerate the full key or signature spaces.

| Draft | Lean declarations | Scope |
| --- | --- | --- |
| §2 | `uniqueSource`, `fixedHash_injective` | For a bounded shift, each target has one source. Even with a mask-dependent hash, the same seed and response force the same mask. |
| §2 | `recoverSymbol`, `recoverHigh` | The intervals decode correctly for both profiles. Given the residual identities and guards, the rounded digit is recovered across modular wraparound. |
| §3 | `profiles`, `plansExist`, `plansNonempty` | Under independent uniform seeds and masks and a common postcheck, all observable events on the return value and retry count have equal counts, including exhaustion at 512 attempts. |
| §3 limit | `BoundaryExample.maskDependent` | In a four-draw example, choosing the shift from the mask changes the gate count from two to three. The example rules out dropping independence without an argument. |
| §5 | `ClassicalStep.freshRead`, `priorHit`, `rejectedWrite` | Local classical oracle changes, given a prefix determined by prior reads, a bound on input multiplicities and a continuation independent of a rejected draw's private data. |

## How often can a commitment occur?

For a fixed matrix, choose either profile, any message and any target commitment. Consider the fraction of masks that produce that target **before rejection**. Section 4 bounds the average of this fraction over a uniform matrix, even when all three choices depend on the matrix.

**Both rank properties are proved for both profiles.** [MatrixRank.lean](MatrixRank.lean) combines them in `expandedPointMass`. For uniform expanded NTT matrices and uniform mask offsets the mean probability is strictly below $2^{-2303}$. The choices of profile, output translation and target can all depend on the matrix. This is a pre-rejection average. It gives no bound of that size for an individual fixed key.

[PointMass.lean](PointMass.lean) multiplies out the denominators to use natural numbers. Its intermediate theorem `pointMass` takes two counting hypotheses. The following modules supply both for the concrete model.

- `digitDistance` and `translated` show that the square of a target count is bounded by the number of close ordered pairs. Translation cancels, so this bound works for every message.
- [Counts.lean](Counts.lean) proves the sum over common-zero patterns in `averageClose`, the average-of-squares inequality in `squareSum` and the two-profile calculation in `twoProfiles`. Each profile keeps its own count of masks.
- `numeric` checks the strict numerical inequality with kernel arithmetic. `numericLimit` shows that the same estimate is too large to certify $2^{-2304}$. The actual maximum could be smaller. `slotResidue` and `maskSize` check the coordinate injection and minimum width used in the model.
- `hintDistance` separately checks the §7 error bound of 523777 for either value of a hint bit, including a hint that an honest signer would never generate.

The two counting bounds in `ProjectionBounds` concern the number theoretic transform (NTT). For a difference with exactly $d$ common zero positions across the five polynomials, they bound the fraction of pairs in that pattern by $262437^{-5d}$ and the fraction of close matrices for a fixed pair by $(1047553/8380417)^{6(256-d)}$. Both counts follow from the coordinate properties below. Neither uses signatures observed in the experiments.

### Evaluation and interpolation

[Modulus.lean](Modulus.lean) proves the divisor and cancellation facts for 8380417. It checks that the 256 points $1753^{2\,\mathrm{BitRev}_8(i)+1}$ from [FIPS 204 §2.5](https://doi.org/10.6028/NIST.FIPS.204) are distinct roots of $X^{256}+1$. These computations reduce in the Lean kernel.

[Interpolation.lean](Interpolation.lean) proves `determine` by synthetic division. The highest $256-d$ coefficients and the values at any $d$ distinct evaluation points determine a polynomial. Taking all 256 points gives an injection, hence a bijection on the finite space. The proof defines the mathematical inverse by unique existence. This does not check a particular butterfly implementation.

### From algebra to counts

[Ranks.lean](Ranks.lean) proves both counting bounds given two **coordinate separation** properties. Its `pointMassFromRanks` theorem uses all $8380417^{7680}$ matrices and both full uniform mask boxes. [Space.lean](Space.lean) proves the enumerations have the required sizes and no duplicates. It counts by injection, so the checker never materializes those spaces.

| Coordinate property | What Lean derives from it |
| --- | --- |
| `MaskRank` — with the second mask and the pattern fixed, some $1280-5d$ entries of the first mask determine the rest. | `sourceCount` counts pairs using the whole second mask and only those entries of the first. |
| `MatrixRank` — for a fixed mask pair, some $7680-k$ matrix entries and $k=6(256-d)$ selected image differences together determine the matrix. | `matrixCount` uses only 1047553 possibilities for each of those $k$ differences on the proximity event. |

[MaskRank.lean](MaskRank.lean) proves `maskRank160` and `maskRank320` for the actual evaluation pattern, including the all-zero and no-zero cases. For each of the five mask polynomials, keep the highest $256-d$ coefficients. At the $d$ common zeros, the two candidate masks must both agree with the fixed second mask. Interpolation gives equality in the field, and each mask width is smaller than the modulus, so equality of offsets follows.

[MatrixRank.lean](MatrixRank.lean) proves `matrixRank160` and `matrixRank320`. The expanded matrix is stored in NTT order, as in the signer's row dot products. The masks and output are in coefficient order. Write $h=256-d$.

1. For each active frequency, choose a column where the two transformed masks differ. In each of six rows retain the other four entries. At each common zero retain all five.
2. Read the highest $h$ coefficients of each output difference. At the $d$ common zeros the transformed difference vanishes. Interpolation determines each full output difference.
3. At an active frequency the four retained entries give the same terms for any two candidate matrices. Cancel the nonzero mask difference in the remaining term to identify the omitted entry.

This retains $7680-6h$ matrix coordinates and reads exactly $6h$ output coefficients. In particular, equal masks require no output reads. The theorem uses all 7680 uniform field entries. It does not replace that distribution with a short seed.

### Applying the result to the input intervals

[Translation.lean](Translation.lean) proves `intervalPointMass` for the masks themselves. In each coordinate, `draw` takes the lower endpoint, subtracts 196, adds the uniform offset and reduces modulo 8380417. The lemma `translatedHigh` proves that this shift before matrix multiplication gives the same high digits as adding the image of the shift after multiplication.

The final theorem allows the lower endpoints, profile and target to depend on the entire expanded matrix. It counts the masks producing the selected high digits directly. It has no rank, linearity or probability-bound hypotheses.

## Adaptive classical simulation

[Classical.lean](Classical.lean) proves `fixedSetup` for a decision tree with at most $Q$ external reads and $T$ signing attempts on every path. Queries and messages can depend on earlier replies. Each rejection gives the same failure symbol, so the continuation learns no private data from a rejected attempt. An early stop counts every unused random tape.

For a fixed setup, let $B$ bound the number of draws hitting any one oracle input out of $N$ equally likely draws, uniformly over messages. The absolute probability difference between real reads and fresh challenges with writes only on success is at most $T(2Q+T)B/N$.

- `exchangeCount` swaps a fresh oracle cell with an independent seed, preserving the weighted history.
- `suffix` bounds the effect of a rejected write while allowing later adaptive reads and simulated overwrites.
- `adaptive` composes these steps by induction. Each prior private signing read is counted. No proof step divides by a rejection probability.

[Setup.lean](Setup.lean) supplies the full finite random oracle, both mask profiles and the matrix average. Each attempt draws both mask vectors and ignores the unused one to give every branch the same denominator. For each matrix, `peak` takes the worst hit count over all requests and target inputs. `averagePeak` bounds the square of the sum of these maxima via the verified projection counts from §4. The proof never assumes that the target or the message is independent of the matrix.

The `freshAverage` theorem gives the §5 bound for real reads versus independent seeds with writes only on success. It uses the full expression for $e^2$, without rounding it to a power of two. The public simulator requires a separate equality of transition laws.

### The public residual

[Residual.lean](Residual.lean) constructs $t=As_1+s_2$ modulo $q$ from any two short secret vectors. It models multiplication by a signed monomial as iterated negacyclic rotation. `actionSmall` proves the bound of 196 for 49 signed terms, and `actionSpec` proves their pointwise NTT action. Using `dotScale`, the theorem `residualEq` proves $Ay-cs_2=Az-ct$ modulo $q$ for every mask and challenge, with $z=y+cs_1$.

## Key recovery and verification bounds

[Bounds.lean](Bounds.lean) proves the following individual claims.

- `shift196` bounds each signed negacyclic product coefficient by 196 given 49 terms and input coefficients of magnitude at most four.
- `uniformWitness` bounds the fraction of **uniform replacement** values of $t$ with a short witness by $2^{-26399}$. This holds for any fixed map from the $9^{2816}$ possible short pairs. Real key generation supplies a witness by construction. The reduction from real to uniform remains open.
- `shortError` gives the §7 coefficient bound 724481 for every Boolean hint. `verificationIdentity` checks the modular identity assuming the decomposition of the full relation, and `differenceBound` checks the §8 coefficient bound 1448962. The forking argument remains open.

## Open work

The connection to the implemented signer, the link from ring arithmetic to the shared postcheck, the quantum-query analysis and the security reductions remain open. These results establish no concrete security level.
