# What the source trace proof covers

The target is conditional trace equality. Compare two defined executions with
the same public inputs, allocation layout, environment outcomes and explicitly
released decisions. The abstract machine must visit the same control locations
and expose the same modeled operands for every finite prefix, even when its
private operands differ. This is a safety property. It supplies no probability
bound for a release and no claim of equal wall-clock time.

## From C to the certificates

Run `python3 verification/flow.py` with Clang and OpenSSL development headers,
then `sh proofs/check.sh` with Lean 4.22.0. The first command regenerates in
memory and compares against [FlowSites.lean](../proofs/FlowSites.lean).
Use `--write` only for a reviewed change. Both builds must produce identical
dependency rules after normalizing the public API names. The constants and
number of dynamic iterations can differ between modes. No comparison of
44-mode traces against 65-mode traces is intended.

The extractor parses both pinned translation units with the ordinary headers.
Starting at all five public functions it follows direct calls. Per build the
30 functions have 123 calls, 45 loops, 33 if statements, 35 short-circuit
operators, 7 conditional expressions and 103 array subscript sites. It checks
public argument requirements at internal calls and treats the 22 external
callees as a boundary. These are static counts.

Each function has a separate certificate. A source declaration gets a slot.
Slots 0 and 1 represent opaque private data and observations. A rule records
a destination and **all required dependencies**, including the old value for
compound updates. Branch predicates, short-circuit guards, index and pointer
expressions, member bases and required public call arguments are observations.
The checker propagates private dependencies through assignments to a fixed
point across all paths. Loads through pointers are opaque, with the explicit
exceptions below. This overapproximation avoids relying on a particular
sequence of loop iterations. The checker rejects private dependencies reaching
observations outside the event policy.

[SourceFlow.lean](../proofs/SourceFlow.lean) checks the rule format and proves
one-step preservation. Each instruction computes a value from its listed
slots and a shared environment event. Only observations affect the next
control location. Induction gives equality of each finite trace prefix for
any control graph covered by a checked certificate. Lean checks all 975 rules
with kernel reduction. `sourcePrefixes` applies to each of the 30 certificates.
The graph coverage premise, choice of events, low initialization, external
contracts and fidelity of the Clang-to-rule mapping remain trusted. Lean
does not execute the C abstract machine or prove a compiler refinement.
In particular the per-function argument and return checks are performed by
the extractor, outside the Lean theorem.

## Public values and events

- Public inputs include the mode, message, lengths, tag, budget, limit, public
  key and the memory layout. Pointees are private by default. The size table is
  immutable. The public matrix expansion assumes the same stream from the
  same public seed. The remaining budget is public and its updates are tracked.
- Assume matching statuses, output lengths, handles and allocation addresses
  at provider boundaries. The model includes call arguments such as addresses
  and lengths. It excludes the internals of libc, OpenSSL, the RNG and allocator.
  The key material, samples and intermediate polynomial values are private.
- There are ten explicit source sites for nine decision kinds. Key expansion
  and encoding expose their result. The attempt exposes buffer completion
  at its return and its status to the retry loop. The final comparison exposes
  equality. Recovery exposes two sign choices and the zero-magnitude,
  interval and carry decisions. These decisions also apply when the signer
  checks a candidate **before** publication. No candidate byte array is
  silently reclassified as public.
- In particular the theorem conditions on the retry history and the decisions
  taken on errors. It gives no proof that their distribution is independent
  of the key. A whole-signer constant-time claim would exceed this result.

Instruction latency, compiler transformations, speculation, cache behavior
beyond modeled addresses, contention, faults, power and electromagnetic
emissions are outside this model. Defined behavior and the API's disjoint,
live buffers and exclusive ownership are prerequisites. WP covers the
separate obligations listed in [the C guide](README.md).
