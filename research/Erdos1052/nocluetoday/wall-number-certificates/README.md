# Classifying the unitary perfect numbers with repeated odd prime power 5⁴

The sole unitary perfect number whose only repeated odd prime is 5 and whose exponent at 5 equals four is **146361946186458562560000**. The uniqueness calculation covers arbitrarily many simple primes of arbitrary size. Charles Wall reported this number in 1969 and published a proof that it is the fifth unitary perfect number in 1975. The calculation here concerns its entire prime-power family. [Wall's paper](https://doi.org/10.4153/CMB-1975-021-9)

## Verification

Run `python3 verify.py` with standard Python. It checks 4,479 recursive Lucas primality certificates, all 255 small positive exponents of two, and three trees totaling 73,844 states. The independent, larger tree can be checked by `python3 verify.py --unrestricted`. This certificate has 1,118,468 states and needs fewer arithmetic hypotheses. The supplied programs check all children and every bounding inequality with integers. A candidate can be rejected as composite only by an explicit factor or a failed Fermat congruence.

## A proof using the larger tree

Write a potential solution as n = 2ᵐ · 625 · product(P), where P consists of distinct odd primes other than 5. For positive m the sum of unitary divisors gives

```text
(2^m + 1) · 626 · product(p+1 for p in P) = 2^(m+1) · 625 · product(P).
```

Every odd prime divisor of a successor p+1 other than 5 belongs to P and occurs only once in the product of all successors. The factor 313 of 626 forces 313 into P. Its successor 314 forces 157, whose successor 158 forces 79. The prime 313 cannot divide a successor since its one occurrence on the right is already used by 626. At most four factors of 5 can occur in the successor product.

Set R = (626/625) · product((p+1)/p for p in P). Under exactly these support and multiplicity conditions the larger tree proves that R < 2 implies (1+2⁻¹²⁷)R < 2. The equation requires (1+2⁻ᵐ)R = 2 and hence R < 2. This excludes every m ≥ 127.

For 1 ≤ m ≤ 255 the verifier factors 2ᵐ+1, inserts its odd prime divisors other than 5 alongside 313, and repeatedly inserts all odd prime factors other than 5 of each successor. This recovers P exactly. A largest missing prime would have to come from some successor p+1; since that successor is even and at least twice the missing prime, p is larger and would already have been included. The exact balance holds only for m = 18 and P = {3,7,11,13,19,37,79,109,157,313}. Multiplication recovers the stated number. At m = 0 any additional odd prime makes the unitary sum divisible by four while 2n is two modulo four. The remaining possibility 625 has unitary sum 626.

## Why the trees cover every finite support

At each node let X be the primes included so far and let p be the least missing prime. All odd factors of p+1 other than 5 are smaller than p and belong to X. Each can occur at most once and must still be unused in the product of successors. The verifier enumerates all possibilities p+1 = 2ⁱ5ʲd below a stored cutoff, with d a product of unused primes and j within the remaining budget for powers of 5. It checks the exact set of children. Any prefix already giving R ≥ 2 can be omitted.

For a completion with all further primes above the cutoff, connect each extra prime to one smaller prime divisor of its successor, preferring another extra prime. Each chosen divisor outside 2 and 5 has at most one incoming edge. The extra primes therefore split into paths whose consecutive members in increasing order satisfy p′ ≥ 2p−1. Starting at r, their contribution to the ratio is bounded by (r+1)/(r−1), by telescoping. A path starts either with a successor using an unused prime of X, a factor of 5, or a pure power of two. The first two types have bounded multiplicities. For the third, at most one start 2ⁱ−1 is possible for each i; multiplying the path bounds for these starts gives at most (r+1)/(r−3) when all starts are ≥ r > 3. The verifier computes a lower bound on the possible starts of each type and checks the resulting rational upper bound by exact cross-multiplication.

The shorter proof partitions the positive exponents m ≥ 256 as follows.

| Residue of m | States | Least exponent sufficient in this tree | Additional constraint |
|---|---:|---:|---|
| Odd | 34 | 10 | The seed 2ᵐ+1 uses the sole factor of 3. |
| 2 modulo 4 | 73,753 | 110 | The seed uses a factor of 5. |
| 0 modulo 4 | 57 | 13 | The unique member of P congruent to 2 modulo 3 is 1 modulo 8 and divides the seed. |

For the last row 2ᵐ+1 is 2 modulo 3 and is coprime to 5. Some seed prime r is therefore 2 modulo 3. It forces 3 into P, and no second successor can use 3. Since r divides the seed, it cannot divide a successor. Writing m=4k gives (2ᵏ)⁴ = −1 modulo r. Its order is eight, so r = 1 modulo 8.

The path estimates and upstream case splits build on earlier project work. The public comparison includes a merged high-exponent case and separate submissions for a remaining even branch. The certificate in this directory covers the family directly. [Merged high-exponent case](https://github.com/lefttosolve2/open-math-agents/pull/39212) · [Earlier even-branch submission](https://github.com/lefttosolve2/open-math-agents/pull/45761) · [Another even-branch submission](https://github.com/lefttosolve2/open-math-agents/pull/50025)
