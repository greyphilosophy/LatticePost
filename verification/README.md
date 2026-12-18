# Defensive verification of the C reference

Run `python3 verification/wp.py` at the repository root. The tested toolchain is
Debian 12 Frama-C 25.0-beta Manganese, Why3 1.5.1 with the Z3 driver configured,
Z3 4.8.12 and CVC4 1.8. Run `why3 config detect` on a fresh installation. Use
`--out DIR` for a new directory containing the annotated copies, WP logs,
per-function JSON, solver input and responses. Each build uses C11, x86-64,
the WP Typed memory model and the default `-wp-rte` checks.

The sidecars use one-based source line numbers. The overlay checks the existing
SHA-256 pins, adds specification comments and explicit external function bindings
in temporary copies, then checks that removing these insertions reproduces the
files exactly. Verification headers stand in for libc and OpenSSL. The three
typed zero-fill contracts avoid unsafe memory model casts. The complete-array
and complete-polynomial calls must each prove the exact byte count and
writable destination. All uses ignore the return value of the memory routine. Never use these headers for
the executable. Proofs depend on C semantics, the contracts of any called
functions, the front end, WP, Why3 and Z3. Each run starts with an empty
offline proof cache. WP labels externally exported tasks as failed in this
mode. The runner reconciles every task against the report, strips the single
Why3 file header and requires Z3 or CVC4 to answer `unsat` on the unchanged SMT-LIB
body. An inconclusive solver run may retry the identical formula with another
solver or another Z3 configuration. A missing goal or unresolved result fails the run.

## Coverage

- `layout` covers tag classification, the public size table's index, upper
  bound and zero case, the width calculation for valid tags, and the
  conditional reads, shifts and 20-bit upper bound in `field` under its
  span and width assumptions. See also the separate [source correspondence](../docs/source-correspondence.md)
  and exact integer table checks.
- `math` checks the product, centered representative and high-part formulas
  on their stated domains. It also checks the single subtraction formula
  below three moduli and the canonical range of signed reduction. It checks the reciprocal residue bound
  using the separately proved widened product estimate.
- `scans` checks the sampler and challenge loops, including variants, array
  boundaries, shift counts, frame conditions and Boolean returns. The
  preconditions require valid disjoint buffers and a bounded public sampler
  divisor. The resulting offsets are bounded by 20 bits. These checks do not prove the resulting probability law.

- `transforms` and `products` check bit-reversal, forward and inverse stage
  bounds, loop variants, the final inverse coefficient range and the two
  polynomial product wrappers. The stage predicates enumerate each permitted
  stride. These contracts do not assert transform equivalence.
- `packing` bounds the bytes touched by each output field. `finish` checks
  finishing-loop safety under the coefficient ranges in the contract and
  exactly Z response visits, W residual visits and W times OMEGA hint visits,
  including when the candidate is rejected.
- `provider` proves frame layout including the exact label, tag and message,
  XOF wrapper safety, and bounds and variants in matrix expansion. Opaque
  handles, effects on provider state and the XOF content are external.
- `encode` and `decode` check buffers, integer safety under the selected
  runtime checks, Boolean results and loop variants. Encoding uses the
  exact size for each valid tag, linked to the public size table by WP. Decoding discharges
  the conditional read contracts for the packed response.
- `recovery` proves on the public C entry point that success is equivalent to
  receiving 1 from the verifier in that call. A ghost variable starts at
  zero and records the actual reply. Every other return leaves all supplied
  output bytes zero. This relies on the provider and memory contracts and
  does not prove cryptographic validity. Buffers must be disjoint, live and
  sized as advertised. The model assumes separation from the static label.
- `keys` checks the raw key decoding bounds and transformation calls.
  `lifetime` covers key setup and the disposal call. A returned key has the
  requested nonzero budget and its public bytes match the caller's output.
  Failed creation clears the supplied output. The allocation declarations
  in [allocation_model.h](include/allocation_model.h) take caller references
  solely to state freshness relative to live objects. They assume usable,
  disjoint storage or null. Retirement has no modeled effect on surviving
  objects. Liveness, lack of leaks and physical erasure are separate issues.
  The public constructor has no general frame postcondition.
- `attempt` proves all call preconditions and loop obligations for a complete
  signing attempt under the stated layout and lower-endpoint ranges. Any
  nonfatal return has exactly the three visit totals above. Each iteration
  separately justifies the input bounds used by the finishing proof.

[WordFacts.lean](../proofs/WordFacts.lean) checks the mathematical statements
in [word_facts.h](include/word_facts.h) separately. WP imports them as ACSL
axioms. Review of the correspondence between nonnegative ACSL integers and
Lean naturals, signed integer remainders, bit operations and shifts is manual. Run `sh proofs/check.sh`
as well as the WP check. No solver result proves that correspondence.

This is incremental verification. A passing group establishes its listed
contracts and generated safety obligations only. No deployment, hardness or
hardware timing claim follows.

See [the conditional trace proof](flow.md) for source-level side-channel coverage.
