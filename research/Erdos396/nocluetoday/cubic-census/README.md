# Cubic-family search for Erdős 396

Across ten cubic families, all 574,865,586 window tests produced a certified deficient prime. This counts tests. A number can occur in more than one family.

For each listed `(A,B,M)` and positive integer `x`, let `base = (x³−A*x−B)/M`. The search covers all integral bases from 20,021,368,432,952,099 inclusive to `2^63−40` exclusive. It tests the 18 endpoints `base+h`, `0 ≤ h < 18`. For every endpoint, one prime divides the 18-term falling factorial to a higher power than it divides the central binomial coefficient.

| A | B | M | Window tests |
|---:|---:|---:|---:|
| 169 | 0 | 120 | 60,781,752 |
| 91 | 30 | 60 | 57,890,988 |
| 589 | 420 | 840 | 49,830,516 |
| 49 | 0 | 24 | 59,242,302 |
| 43 | 6 | 12 | 56,424,762 |
| 61 | 12 | 24 | 59,242,284 |
| 79 | 0 | 30 | 61,264,152 |
| 181 | 60 | 120 | 60,781,716 |
| 229 | 60 | 120 | 60,781,734 |
| 49 | 0 | 15 | 48,625,380 |

## Reproduction

Use Python 3.10 or later and a C++20 compiler with 128-bit integers. `python3 replay.py --chunk 0` runs a single chunk. `python3 replay.py` replays the full census, using a temporary directory for the two executables and certificates. Each manifest row records the half-open parameter range, counts and SHA-256 digest of its little-endian certificate data.

The enumerator finds obstructions using prime factors and base-prime carries. The independent checker reconstructs each integral base, proves the obstruction prime using complete recursive Lucas certificates, and recomputes both valuations at the actual endpoint with factorial quotients. An unresolved or incorrect certificate fails the replay. The full search found no width-18 witness in the specified families and ranges.
