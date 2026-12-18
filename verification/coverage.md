# Verification coverage

The counts below come from the pinned C and the proof reports. Each mode
has a separate WP run. Both produce the same abstract source dependencies.
The last two columns count discharged WP obligations, including split paths,
frame checks, call preconditions, loop variants and postconditions. Each
mode includes 115 pointer formation and 15 signed conversion checks. These
counts measure coverage only. See the [contract scope](README.md) and
[observable events](flow.md) before interpreting the results.

| C function | Loops | Subscripts | Flow rules | WP 44 | WP 65 |
|---|---:|---:|---:|---:|---:|
| `attempt` | 9 | 21 | 217 | 278 | 278 |
| `center` | 0 | 0 | 1 | 8 | 8 |
| `challenge` | 4 | 5 | 37 | 48 | 48 |
| `decode` | 2 | 2 | 35 | 66 | 66 |
| `dot` | 2 | 5 | 19 | 33 | 33 |
| `encode` | 3 | 4 | 32 | 70 | 70 |
| `expand_key` | 4 | 11 | 109 | 165 | 165 |
| `expand_matrix` | 3 | 8 | 41 | 62 | 62 |
| `field` | 0 | 3 | 12 | 15 | 15 |
| `finish_trial` | 5 | 17 | 61 | 174 | 174 |
| `frame` | 0 | 1 | 9 | 18 | 18 |
| `high` | 0 | 0 | 1 | 3 | 3 |
| `inverse` | 4 | 7 | 34 | 58 | 58 |
| `lp_bytes` | 0 | 1 | 6 | 10 | 10 |
| `lp_free` | 0 | 0 | 4 | 4 | 4 |
| `lp_new` | 0 | 0 | 56 | 23 | 23 |
| `lp_recover` | 0 | 1 | 60 | 457 | 457 |
| `lp_sign` | 1 | 0 | 111 | 510 | 510 |
| `mul` | 0 | 0 | 2 | 3 | 3 |
| `ntt` | 3 | 5 | 26 | 43 | 43 |
| `product` | 1 | 3 | 12 | 22 | 22 |
| `put_field` | 0 | 3 | 14 | 19 | 19 |
| `radix` | 0 | 0 | 9 | 11 | 11 |
| `reduce` | 0 | 0 | 1 | 8 | 8 |
| `residue` | 0 | 0 | 5 | 4 | 4 |
| `roots` | 2 | 1 | 13 | 22 | 22 |
| `sample` | 2 | 5 | 27 | 48 | 48 |
| `subtract_q` | 0 | 0 | 2 | 6 | 6 |
| `width` | 0 | 0 | 2 | 8 | 8 |
| `xof` | 0 | 0 | 17 | 28 | 28 |
| **Total** | 45 | 103 | 975 | 2224 | 2224 |

Mode 44 uses the lp44 prefix on public symbols. This table uses their
common source names. Each loop's report includes the variant decrease
and nonnegativity checks. Subscripts count sites in the Clang AST.
Other modeled address calculations include member access, address
formation and pointer offsets. See the extraction rules for details.
