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

[PointMass.lean](PointMass.lean) proves `pointMass` under the two hypotheses in `ProjectionBounds`. It multiplies out the denominators to express the strict bound $2^{-2303}$ using only natural numbers. The theorem is conditional. It gives no guarantee about a particular deployed key.

- `digitDistance` and `translated` show that the square of a target count is bounded by the number of close ordered pairs. Translation cancels, so this bound works for every message.
- [Counts.lean](Counts.lean) proves the sum over common-zero patterns in `averageClose`, the average-of-squares inequality in `squareSum` and the two-profile calculation in `twoProfiles`. Each profile keeps its own count of masks.
- `numeric` checks the strict numerical inequality with kernel arithmetic. `numericLimit` shows that the same estimate is too large to certify $2^{-2304}$. The actual maximum could be smaller. `slotResidue` and `maskSize` check the coordinate injection and minimum width used in the model.
- `hintDistance` separately checks the §7 error bound of 523777 for either value of a hint bit, including a hint that an honest signer would never generate.

The two counting bounds in `ProjectionBounds` concern the number theoretic transform (NTT). For a difference with exactly $d$ common zero positions across the five polynomials, they bound the fraction of pairs in that pattern by $262437^{-5d}$ and the fraction of close matrices for a fixed pair by $(1047553/8380417)^{6(256-d)}$. These are separate counting obligations. Neither uses signatures observed in the experiments.

### Evaluation and interpolation

[Modulus.lean](Modulus.lean) proves the divisor and cancellation facts for 8380417. It checks that the 256 points $1753^{2\,\mathrm{BitRev}_8(i)+1}$ from [FIPS 204 §2.5](https://doi.org/10.6028/NIST.FIPS.204) are distinct roots of $X^{256}+1$. These computations reduce in the Lean kernel.

[Interpolation.lean](Interpolation.lean) proves `determine` by synthetic division. The highest $256-d$ coefficients and the values at any $d$ distinct evaluation points determine a polynomial. Taking all 256 points gives an injection, hence a bijection on the finite space. The proof defines the mathematical inverse by unique existence. This does not check a particular butterfly implementation.

### From algebra to counts

[Ranks.lean](Ranks.lean) proves both counting bounds given two **coordinate separation** properties. Its `pointMassFromRanks` theorem uses all $8380417^{7680}$ matrices and both full uniform mask boxes. [Space.lean](Space.lean) proves the enumerations have the required sizes and no duplicates. It counts by injection, so the checker never materializes those spaces.

| Coordinate property | What Lean derives from it |
| --- | --- |
| `MaskRank` — with the second mask and the pattern fixed, some $1280-5d$ entries of the first mask determine the rest. | `sourceCount` counts pairs using the whole second mask and only those entries of the first. |
| `MatrixRank` — for a fixed mask pair, some $7680-k$ matrix entries and $k=6(256-d)$ selected image differences together determine the matrix. | `matrixCount` uses only 1047553 possibilities for each of those $k$ differences on the proximity event. |

[MaskRank.lean](MaskRank.lean) proves `maskRank160` and `maskRank320` for the actual evaluation pattern, including the all-zero and no-zero cases. For each of the five mask polynomials, keep the highest $256-d$ coefficients. At the other $d$ evaluation constraints, the two candidate masks must both agree with the fixed second mask. Interpolation gives equality in the field, and each mask width is smaller than the modulus, so equality of offsets follows. The matrix property is still open. The mask widths are 524483 and 262437. Matrix-dependent profile selection, translation and target choice are all allowed.

## Key recovery and verification bounds

[Bounds.lean](Bounds.lean) proves the following individual claims.

- `shift196` bounds each signed negacyclic product coefficient by 196 given 49 terms and input coefficients of magnitude at most four.
- `uniformWitness` bounds the fraction of **uniform replacement** values of $t$ with a short witness by $2^{-26399}$. This holds for any fixed map from the $9^{2816}$ possible short pairs. Real key generation supplies a witness by construction. The reduction from real to uniform remains open.
- `shortError` gives the §7 coefficient bound 724481 for every Boolean hint. `verificationIdentity` checks the modular identity assuming the decomposition of the full relation, and `differenceBound` checks the §8 coefficient bound 1448962. The forking argument remains open.

## Open work

The matrix coordinate property and the connection to the signer in §4, the link from ring arithmetic to the shared postcheck, composition across adaptive signing requests, the quantum-query analysis and the security reductions remain open. These results establish no concrete security level.
