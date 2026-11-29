# Unitary perfect numbers with a single repeated odd prime of exponent seven

The certificates exclude a unitary perfect number whose only repeated odd prime is 3 and whose exponent at 3 is seven. The computation puts no upper bound on the number or size of the remaining prime divisors. It addresses one case of Erdős problem 1052. The finiteness question for all unitary perfect numbers remains open.

This is a reproducible computational result. Python checks the finite cases with integer arithmetic. The companion Lean source proves the path estimates and the soundness of the high-exponent checker for its original modulus. This package also uses the weaker modulus 1024 and fixed Fermat prime divisors. The full conclusion of this package has not yet been checked by Lean.

## Reproduce

Run `python3 verify.py` with standard Python 3. The script verifies 4,488 recursive primality certificates, reconstructs the exact prime support at each of the 255 small exponents, verifies the forced Fermat divisors, and checks every branch and every tail inequality in the five trees. Allow a few minutes and roughly a gigabyte of memory. The table gives counts of search states. Different rows can contain the same prime support.

| Case for the exponent of two | States | Largest cutoff in bits |
| --- | ---: | ---: |
| Twice an odd number | 25,227 | 55 |
| Four times an odd number | 75,279 | 57 |
| Eight times an odd number | 105,854 | 55 |
| Sixteen times an odd number | 3 | 6 |
| Odd, or divisible by 512 | 1,283,896 | 68 |

## Why the cases cover every exponent

Write the number as `2^m · 3^7 · product(P)`, where P is a set of distinct primes greater than three. For positive m, the unitary divisor sum gives the exact balance

```text
(2^m + 1) · 2188 · product(p + 1 for p in P)
    = 2^(m + 1) · 2187 · product(P).
```

At m = 0, the unitary divisor sum still contains the factor 2188, which is divisible by four, while twice an odd number is two modulo four.

For 1 ≤ m ≤ 255, start with 547 and the prime divisors greater than three of `2^m + 1`. Include every prime divisor greater than three of each known prime's successor. This closure equals P. Indeed, any largest omitted prime q must divide some p + 1 on the left of the balance. The even number p + 1 is at least 2q, so p > q. Then p already belongs to the closure, which also contains q. The verifier reconstructs the closure, checks all factor products and prime certificates, and checks the failed balance for each m.

Suppose m ≥ 256. The balance forces 547, 137 and 23 by taking prime factors of successive numbers. The previously formalized small-prime lemma also forces 5 and 7. Each prime greater than three can occur only once on the left because its exponent on the right is one. In particular, neither 547 nor a prime divisor of `2^m + 1` can divide any p + 1. At most seven factors of three can occur on the left after removing the factors of two.

* If m is odd, the seed `2^m + 1` spends at least one of the seven factors of three. Hence the product of successors cannot contain seven factors of three.
* If 512 divides m, write m = 512b. The odd seed is two modulo three, so some prime r congruent to two modulo three divides it. Since r divides `(2^b)^(2^9) + 1`, the multiplicative order of `2^b` modulo r is 1024. Thus r is one modulo 1024 and belongs to P. Before a prime of this shape enters the support, at least one factor of three must remain available for r + 1. The same tree accepts every actual support in the odd case, where this reserve can never be spent.
* In the remaining even cases let t be the exponent of two in m, so 1 ≤ t ≤ 8. The Fermat number `2^(2^t) + 1` divides `2^m + 1` because the quotient of the exponents is odd. For t from 1 through 4 its prime value gives a fixed seed. The four corresponding trees exclude those cases. For t from 5 through 8, the listed Fermat divisors and the forced factors of their successors already contradict the balance. The verifier checks their primality and their Fermat congruences directly.

## Why each tree includes unbounded prime factors

At a node let X be the known support and let O consist of its members still permitted to divide a future successor. Write j for the number of unused factors of three. The least omitted prime must have successor of the form `2^i · 3^a · d` with i ≥ 1, a ≤ j and d a product of distinct members of O. All other prime factors of that successor would be smaller than the least omitted prime. The verifier enumerates this form below the supplied cutoff and checks that every permissible candidate appears as a child. A failed Fermat congruence or a nontrivial proper divisor certifies each compositeness exclusion.

For the tail, choose a simple odd prime factor of each successor when possible, preferring factors outside X. These edges form disjoint paths. They descend by at least a factor of two in p + 1, and no prime is used twice. A path with smallest member r contributes at most (r + 1)/(r − 1) to the product of unitary divisor ratios. A path can end at an open prime, at one of the remaining factors of three, or at a prime whose successor is a power of two. Distinct powers of two are geometrically spaced. This gives a combined bound (u + 1)/(u − 3) for the last class when its smallest possible prime is u. The verifier bounds each other class by finding its first eligible root in a finite interval, or using the upper endpoint of that interval as a lower bound. It then checks by exact cross multiplication that even the resulting upper bound is less than two. The argument covers arbitrarily large primes beyond each cutoff.

The five uncompressed tree hashes are in `checks.json`. The prime certificates use a complete factorization of p − 1 into recursively certified primes and an order witness for every prime divisor. The small-exponent and Fermat-support verification uses those certificates without a factoring library.

The unitary balance, path arguments and forced small primes are available in [the companion Lean checker](../single-seed-certificate/FullSeed.lean). The related three-seed proof is [upstream PR 47464](https://github.com/lefttosolve2/open-math-agents/pull/47464). Fermat factors were selected from [FermatSearch](https://www.fermatsearch.org/factors/faclist.php) and verified from their integer values.
