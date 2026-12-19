# Connecting the C memory model to Lean

The C checks use Frama-C WP's **Typed** model. Lean now uses selected
definitions from those same verification tasks. This lets us ask what
a checked C effect means for the buffers that the Lean programs read.
The connection is conditional on the contracts, the translation, and
agreement about which call and intermediate values each model describes.

The [refinement proof](refinement.md) discharges several of the assumptions
in the earlier results below. In recovery it derives the verifier input
and copy source from entry memory. In packing it derives the per-field
postconditions from individual reads and writes, then follows the hint
and mask operations to the end of the suffix.

## Two coordinates for each field

A WP address consists of a block identity and an offset. In this model
the first public-key element is one cell after the start of the signer.
The preceding field is a 64-bit budget, so that same element is eight
bytes from the start of the native object. Alignment can also insert gaps.

| Mode | Object or field | WP cells | Native bytes on x86-64 |
| --- | --- | ---: | ---: |
| 44 | Signer size | 8,801 | 31,080 |
| 44 | Workspace size | 16,724 | 39,776 |
| 44 | Offset of the trial signature | 7,645 | 10,720 |
| 65 | Signer size | 14,305 | 51,176 |
| 65 | Workspace size | 21,483 | 52,216 |
| 65 | Offset of the trial signature | 9,211 | 13,052 |

[The layout check](memory_layout.py) uses a C program that prints only sizes
and offsets. It checks those results with independent WP assertions on a
temporary annotated translation unit. For each of eight signer fields and
15 workspace fields, a separate probe asks WP to prove that validity of the
parent entails validity of the member. The checker requires a solver proof
and reads the block extent, shifts and field lengths from that obligation.
It sums the two shifts for each nested trial member. It checks the scalar
sizes, polynomial stride and first coefficient offset as well.

[MemoryLayout](../proofs/MemoryLayout.lean) records both coordinates.
[MemoryObjects](../proofs/MemoryObjects.lean) proves the bounds, alignment
relative to an aligned object, and disjointness of distinct members of
the same object. Within a member, two indices name the same typed cell
exactly when they name the same native starting byte. These statements
concern named scalar elements. Padding has no Lean value here.

## What crosses the proof boundary

[The translator](memory_bridge.py) reads the restricted SMT-LIB definitions
from the offline Why3 tasks. It checks the address constructor and both
projections, and translates the selected formulas to
[MemorySource](../proofs/MemorySource.lean). Both modes must supply the
same definitions. The [coverage check](coverage_report.py) also checks
the pinned C files, contracts, commands, goals and solver logs.

The translated fragment includes pointer shifts, inclusion, separation,
read and write validity, pointer formation, four integer ranges, the byte
chunk predicate and the direct integer-array form of `havoc_access`.
The latter says which cells can change in an assigned interval. The
translator omits polymorphic coercions, solver triggers and unrelated
formulas. It does not replay arbitrary SMT proofs in the Lean kernel.

[MemoryCells](../proofs/MemoryCells.lean) proves the frame rules and byte
contract consequences. For example, the copy postcondition compares two
locations **after** the copy. Separation and the frame rule let Lean derive
equality with the source **before** the copy. A tightly bounded one-past
pointer can be formed but cannot be read. Empty updates touch no cell.
[MemoryUpdate](../proofs/MemoryUpdate.lean) constructs concrete updates,
proves that they satisfy the modeled operations, and proves uniqueness of
a typed byte chunk given its frame and the bytes in the changed range.

## What the caller can rely on under those assumptions

| Operation | Result in Lean | Boundary that still needs evidence |
| --- | --- | --- |
| Constructor | [MemoryVectors](../proofs/MemoryVectors.lean) and [MemoryInstall](../proofs/MemoryInstall.lean) recover the public key, digest, budget, roots, matrix and three polynomial vectors from independently addressed chunks. [MemoryHandles](../proofs/MemoryHandles.lean) applies both trial proofs to the reloaded values. | The model places the final arrays computed by the expansion model. Matching every intermediate C store is still open. |
| Packing | [MemoryWriter](../proofs/MemoryWriter.lean) and [MemoryAreas](../proofs/MemoryAreas.lean) derive packing, field readback and preservation of surrounding cells from the per-field contracts. The ordered addresses agree for different values at a fixed destination. | The packed area begins cleared before the first field. Other operations must preserve the byte chunk during the loop. |
| Recovery | [MemoryRecovery](../proofs/MemoryRecovery.lean) constructs the external update from the provider call and status. [MemoryPublish](../proofs/MemoryPublish.lean) proves the exact copy before local cleanup. | The observed verifier frame and reply belong to the same execution. External chunks hide the local stack. The all-index postcondition uses one run independent of the ghost observer index. |
| Nested recovery | [MemoryReuse](../proofs/MemoryReuse.lean) derives all three buffer bounds and separations from the live signer and workspace. Reusing the prefix preserves the key and candidate. A failed return zeroes the destination. An accepted candidate satisfying the recovery guarantee yields the requested message. | Both parent objects must be valid and separate. The provider must accept the intended frame for the success result. |
| Signing | [MemorySigning](../proofs/MemorySigning.lean) relates the returned budget, public key and signature to the signing receipt. On success the published bytes have the strict verification and charged-origin guarantees. | Status and charge count must agree, and the final attempt must match the candidate in memory at the copy site. The copy must survive disposal. No general heap frame is assumed for signing. |
| Disposal | [MemoryLifetime](../proofs/MemoryLifetime.lean) relates the ownership protocol to allocation lengths. Expansion requires live signer and raw storage. Every draw requires live workspace. After disposal no cell in the three modeled blocks remains readable. | The model reserves distinct positive block identities, removes extents on retirement and assumes the owner calls the destructor. It does not model physical wiping or stale pointers after address reuse. |

The allocation map tracks permission to access memory. It does not track
initialization of arbitrary contents. Byte, 32-bit word and 64-bit counter
chunks are separate maps. This proof gives no rule for type punning or
access through arbitrary casts. The Python translators, C front ends,
external contracts, correspondence of manual postconditions, and solvers
remain trusted. Provider internals, compiler preservation, retry information
and hardware timing are separate questions.

## Reproduce and review

Run the [full verification commands](README.md#reproduce). The layout check
needs a native C compiler, OpenSSL development headers, Frama-C and the
pinned Why3 tools. It creates disposable probes. Its 46 member checks and
the native layout assertions are separate from the production-function
counts in the [coverage table](coverage.md).

The [key comparison](../tests/key_path.py) reads back the modeled signer
from a nonzero offset and compares all accepted arrays against the same
fixtures used by C. The [recovery comparison](../tests/recovery_path.py)
runs 56 cases per mode with separate buffers and both adjacent layouts.
The two inputs border the output in opposite orders. The checks cover all
profiles, empty output, absent pointers, incorrect lengths, decoder failure,
and provider outcomes. Guard bytes and neighboring inputs must survive.
Only public synthetic fixtures are used for these comparisons.

If the toolchain or layout changes intentionally, review both generated
diffs. The following commands rewrite tracked files. The ordinary checks
above are read-only.

```sh
python3 verification/memory_bridge.py ../wp-results --write
python3 verification/memory_layout.py --write
```
