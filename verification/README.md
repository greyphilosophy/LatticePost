# Defensive verification of the C reference

Run `python3 verification/wp.py` at the repository root. The tested toolchain is
Debian 12 Frama-C 25.0-beta Manganese, Why3 1.5.1 with the Z3 driver configured,
and Z3 4.8.12. Run `why3 config detect` on a fresh installation. Use
`--out DIR` for a new directory containing the annotated copies, WP logs,
per-function JSON, solver input and responses. Each build uses C11, x86-64,
the WP Typed memory model and the default `-wp-rte` checks.

The sidecars use one-based source line numbers. The overlay checks the existing
SHA-256 pins, inserts only specification comments in temporary copies, then
checks that removing those comments reproduces the files exactly. Verification
headers stand in for the external provider only. Never use these headers for
the executable. Proofs depend on C semantics, the contracts of any called
functions, the front end, WP, Why3 and Z3. Each run starts with an empty
offline proof cache. WP labels externally exported tasks as failed in this
mode. The runner reconciles every task against the report, strips the single
Why3 file header and requires Z3 to answer `unsat` on the unchanged SMT-LIB
body. A missing goal, solver timeout or unknown result fails the run.

## Coverage

- `layout` covers tag classification, the public size table's index, upper
  bound and zero case, the width calculation for valid tags, and the
  conditional byte reads and shifts in `field` under the stated readable
  spans. It does not establish the bit-value postcondition or the caller's
  spans. See also the separate [source correspondence](../docs/source-correspondence.md)
  and exact integer table checks.

This is incremental verification. A passing group establishes its listed
contracts and generated safety obligations only. No deployment, hardness or
hardware timing claim follows.
