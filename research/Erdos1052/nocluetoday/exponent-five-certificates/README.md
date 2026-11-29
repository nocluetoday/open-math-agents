# Excluding the single repeated odd prime power 3⁵

A unitary perfect number cannot have 3 as its only repeated odd prime with exponent five. These integer certificates cover every exponent of two and allow arbitrarily many other primes of unbounded size. The original finiteness question remains open. [Erdős problem 1052](https://www.erdosproblems.com/1052)

The complete family exclusion has also been checked end to end by the Lean kernel. The separate unrestricted gap at exponent 118 was checked by integer arithmetic in Python. [Lean source and build instructions](../exponent-five-lean)

## Verification

Run `python3 verify.py` with standard Python. It checks 4,488 recursive primality certificates, 255 small exponents, forced divisors at eight Fermat levels, and five finite search trees with 20,204 nodes in total. Run `python3 verify.py --unrestricted` to also check the separate 647,362-node certificate. This larger result gives a short proof of the exclusion and a stronger inequality for abstract sets of primes. A rejected composite always has a checked divisor or a failed Fermat congruence. Candidates without an explicit witness remain in the search tree.

## The unrestricted certificate

Let P be a finite set of primes greater than three containing 31 and 61. Write S for the product of their successors p+1. Suppose every prime divisor q>3 of S belongs to P and occurs in S with exponent one. Suppose 61 does not divide S and 3⁶ does not divide S. Define

```text
R = (244/243) · product((p+1)/p for p in P).
```

If R is below two, the unrestricted certificate gives (1+2⁻¹¹⁸)R < 2. It uses only these assumptions about P. In particular it places no congruence restriction on an exceptional prime.

For a unitary perfect number in the proposed family, write n = 2ᵐ · 3⁵ · product(P). Every positive m satisfies

```text
(2^m+1) · 244 · product(p+1 for p in P) = 2^(m+1) · 243 · product(P).
```

The factor 61 of 244 forces 61 into P, and 62 then forces 31. The exponents on the right give all of the listed restrictions on S. The balance requires (1+2⁻ᵐ)R = 2. The certified inequality excludes every m ≥ 118.

For 1 ≤ m ≤ 255, start with 61 and the prime factors greater than three of 2ᵐ+1. Repeatedly add prime factors greater than three of each known successor. This gives P exactly. Otherwise its largest missing member q would divide the successor of another p in P. The successor is even and at least 2q, so p is larger than q and already accounted for. The verifier checks every factorization and the failed balance for every m. At m=0 the unitary sum includes the factor 244, divisible by four, while 2n is two modulo four.

## How the finite search covers arbitrarily large primes

At a search node X, all smaller unknown primes have been excluded. An unused prime c in X can divide at most one further successor. In the least missing prime p, every odd factor greater than three of p+1 must already belong to X and have multiplicity one. Thus the verifier enumerates p+1 = 2ⁱ3ʲd for products d of unused primes, with j limited by the remaining factors of three. It checks every eligible child below the stated cutoff. Including a p that makes R reach two is incompatible with the hypothesis R < 2.

Above the cutoff, follow odd prime factors of successors, preferring a factor outside X whenever possible. The resulting disjoint paths increase from a lower endpoint r, with the next prime at least 2r−1. Each path contributes at most (r+1)/(r−1) to the product of (p+1)/p. Paths ending in an unused member of X or a factor of three have bounded multiplicity. Pure powers of two have at most one endpoint 2ⁱ−1 for each i and together contribute at most (r+1)/(r−3). The program checks the resulting rational inequalities using exact cross-multiplication. Its smallest exponent valid at every unrestricted node is 118.

## The shorter certificate

For m ≥ 256, the odd case spends one factor of three in 2ᵐ+1. When 512 divides m, a prime divisor of 2ᵐ+1 is two modulo three, and the order of a power of two modulo that prime forces it to be one modulo 1024. Both cases use the same 17,456-node tree. For v₂(m) = 1, 2, 3, 4 the fixed divisors 5, 17, 257, 65537 give trees of 64, 1,241, 1,441 and 2 nodes. For v₂(m) = 5 through 8, successor closure directly contradicts the budget or repeats a simple prime. The verifier checks the listed Fermat divisors by modular exponentiation.

The path estimates build on existing project work, including the odd-exponent proof and an earlier high-exponent approach. The project check on the latter PR exceeded its 30-minute limit. The arithmetic here uses separate search trees. [Odd-exponent proof](https://github.com/lefttosolve2/open-math-agents/pull/42246) · [Earlier high-exponent submission](https://github.com/lefttosolve2/open-math-agents/pull/43638) · [Related bounded-box result](https://arxiv.org/abs/2605.20475)
