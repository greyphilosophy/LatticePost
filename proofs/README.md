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

## Open work

The matrix distribution argument in §4, the link from ring arithmetic to the shared postcheck, composition across adaptive signing requests, the quantum-query analysis and the security reductions remain open. These results establish no concrete security level.
