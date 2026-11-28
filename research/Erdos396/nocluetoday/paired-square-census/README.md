# Paired-square candidates for Erdős 396

Every one of the 61,212 candidate endpoints in this census has a prime whose exponent in the 18-term falling factorial exceeds its exponent in the central binomial coefficient. The scope is `18 ≤ n < 10^90` and the following family of candidates.

* An affine form `m*i+c` has `1 ≤ m ≤ 50000`, squarefree `gcd(m,c)`, and takes nonnegative square values at five or more of the eighteen offsets `0,…,17`.
* Two distinct forms together cover at least ten offsets. An endpoint belongs to the pair when both `m*n+c` values are squares.

There are 115 eligible forms and 1,594 qualifying pairs. Enumeration by Pell descent gives 62,774 pair–endpoint incidences and 61,212 distinct endpoints. Rows can share the same deficient prime. The two previously proposed pairs with 149 endpoints have a separate all-Lean proof in `../PairedSquareExclusion.lean`.

## Reproduction

Use Python 3.10 or later with assertions enabled. No packages are required. From this directory run `python3 verify.py`. The verifier reconstructs the endpoints from the 115 forms, replays all 29,534 primality certificates, sums the 18 term valuations, and counts base-prime carries independently of the factorial-quotient computation used in the search.

To reconstruct the form catalog, run `c++ -std=c++20 -O3 forms.cpp -o forms`, then `./forms 50000 > rebuilt.csv` and `cmp forms.csv rebuilt.csv`. Among any five marked offsets two differ by at most four. Factoring their difference of squares enumerates all possible constants for each slope. Bit `i` of the last CSV field indicates a square at offset `i`.

For a nonsquare discriminant the inverse Pell step reduces the positive coordinate until the other coordinate would become negative. The resulting seed satisfies the finite bound implemented in `pairs.py`. A square discriminant gives a finite divisor search. Primality certificates above 64 bits use PARI's ECPP format. The independent verifier uses exact elliptic-curve arithmetic with invertible denominators. The terminal 64-bit primality test uses the first 12 prime bases and the bound of Sorenson and Webster. See the [PARI certificate specification](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert) and [Strong pseudoprimes to twelve prime bases](https://doi.org/10.1090/mcom/3134).
