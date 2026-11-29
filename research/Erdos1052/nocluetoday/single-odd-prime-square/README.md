# The unitary perfect number with one squared odd prime

**Theorem.** Let z be any odd prime and let s be an odd squarefree positive integer coprime to z. If n = 2ᵐ z²s is unitary perfect, then n = 90. Conversely, 90 = 2 · 3² · 5 has unitary divisor sum 3 · 10 · 6 = 180.

The statement allows every prime base, every binary exponent, and arbitrarily many factors in s. This directory supplies the mathematical reductions, exact arithmetic data, and a standard Python verifier. The return-path lemma in `SquareSuccessor.lean` also passed Lean 4.33.1. The complete classification here is a computer-assisted mathematical proof. The general finiteness question about unitary perfect numbers remains open. [Erdős problem 1052](https://www.erdosproblems.com/1052)

Run `python3 -B verify.py` from this directory with assertions enabled. Every discarded composite has a checked factor or failed Fermat congruence. Candidates that survive these tests are retained. The small-seed calculations verify prime certificates and full products. No step treats passing a probable-prime test as a proof of primality.

## 1. Balance and an upper bound on the repeated prime

Write P for the distinct odd primes of s and S for the product of their successors p+1. When m is positive, the unitary divisor formula gives

```text
(2^m+1)(z²+1) S = 2^(m+1) z² product(P).
```

Every odd prime other than z that divides the left belongs to P and occurs there with total multiplicity exactly one. At m = 0, two or more odd prime-power components make the unitary divisor sum divisible by four while 2n is two modulo four. A single odd prime power is also impossible.

In fact z ≤ 2ᵐ+1 for any positive exponent e at the sole repeated odd prime. To see this, suppose z > 2ᵐ+1. Let H contain the elements of P greater than z and set D = zᵉ · product(H). Every prime divisor of D is at least z. Neither the dyadic seed nor any successor of a member of P below z has a common prime factor with D. Each such smaller prime is odd and at most z−2. The balance implies that D divides (zᵉ+1) · product(p+1 for p in H). As D is odd, it still divides the product after dividing each of these even factors by two. The resulting product is strictly less than D, since (zᵉ+1)/2 < zᵉ and (p+1)/2 < p. This contradiction proves the bound.

## 2. Removing the paths that use z

Call a prime bad if repeatedly taking odd prime factors of successors from it can reach z. A prime with z dividing its successor is a source for a bad path read in the reverse direction, from small to large. There are at most two such sources by the balance. Each has value at least 2z−1. A simple prime p can divide the successor of at most one member of P. From each source, all larger primes reached by following these edges therefore form one chain. Every bad prime lies on at least one such chain.

In an increasing chain starting at r, the next member is at least twice its predecessor minus one. The product of (p+1)/p along it is at most (r+1)/(r−1). Indeed its i-th member is at least 2ⁱ(r−1)+1, and the factors obtained by using these lower bounds telescope. Since all factors exceed one, multiplying both source-chain bounds is valid even if the two chains share a suffix. Thus the bad primes contribute at most (z/(z−1))².

Write T for the remaining primes and R for the product of (p+1)/p on T. Every odd divisor prime of a successor in T belongs to T and occurs at most once in their joint successor product. Call a set with these two properties *closed* for this calculation. Balance and the bound on z give

```text
R < 2,                 2 ≤ R · f(z),                 f(z) = z(z²+1)/(z−1)³.
```

Here f combines the bound z/(z−1) for the dyadic factor, the exact factor 1+1/z², and the two path factors. It is decreasing for z > 1 because it equals (1+1/z²)(z/(z−1))³.

## 3. A uniform gap for closed sets of primes

For every closed finite set T of odd primes, R < 2 implies (1+2⁻⁴⁰)R < 2. The verifier checks 148 states in `pure.json.gz` by the following least-missing-prime argument.

At a node X all smaller undecided primes have already been excluded. Let p be the least remaining member. All odd factors of p+1 lie below p and must lie in X. They occur to the first power and must still be unused, meaning that they divide no successor of X. Consequently p+1 is 2ᵏ times a product of distinct unused members of X. The checker derives every candidate below the stored cutoff. It may skip one if its inclusion already makes the ratio reach two, or if an exact witness establishes compositeness.

For the tail choose one smaller divisor for each remaining prime, preferring another remaining odd prime factor whenever possible. The edges partition the unknown primes into disjoint increasing paths. A path starts at a prime whose odd successor factors all belong to X, or at a Mersenne prime. At most one start can be charged to each unused x in X because x occurs in only one successor. The verifier computes lower bounds on each type of start, then uses the telescoping chain bound from Section 2. The pure-power starts have the form 2ᵏ−1. If all are at least r > 3, the product of their chain bounds is at most (r+1)/(r−3). Indeed the reciprocals of these bounds are 1−2/2ᵏ; their product is at least one minus the sum of the geometric series, starting with the least possible k. All tests of the total upper bound use exact integer cross-multiplication.

At Z = 2⁴²+1, the verifier checks f(Z) < 1+2⁻⁴⁰. Thus z < Z. This converts the remaining infinitely many bases into a bounded problem without placing any arbitrary cutoff on n.

## 4. Why the numerator z²+1 has ordinary successor factors

Suppose a prime factor p of z²+1 can reach z through successor divisors. Read its chain in reverse and write each step as pᵢ+1 = kᵢ pᵢ₋₁, starting at z. All multipliers are at least two. The endpoint satisfies p+b = az, where a is their product. Initially (a,b)=(1,0); a step k replaces it by (ka,kb+1). Hence b < a, and equality b+1=a forces every k to be two.

Write tp=z²+1. Since p is odd, its cofactor t is even and is at least two. From z(ta−z) = tb+1 put u=ta−z ≥ 1. Then zu+t ≤ z+u+1 because b+1 ≤ a. Equivalently, (z−1)(u−1) ≤ 2−t, so u=1, t=2 and b+1=a. It follows that z+1 = 2a is a power of two. The Lean file checks this arithmetic for arbitrary finite chains.

Consequently, unless z is a Mersenne prime, every odd prime divisor of z²+1 and its entire ordinary successor closure belong to T. For the two Mersenne primes between 250100 and Z, namely 524287 and 2147483647, direct certified factorizations produce two occurrences of 5 on the left of the balance. The verifier enumerates all Mersenne candidates in the interval and checks these obstructions.

## 5. Four inverse searches

For each interval [l,h], choose the threshold N shown below. The inequality 2 ≤ f(l)R gives an exact enumeration of possible prefixes X = {p in T : p < N}. The verifier builds the least-prime tree from scratch. It prunes a node only when the upper bound of Section 3 is already too small. The five-digit or larger threshold in this step determines which prefixes are recorded and imposes no restriction on the size of an eventual prime.

| Lower base l | Upper base h | Threshold N | Possible prefixes | Sum of inverse list lengths |
|---:|---:|---:|---:|---:|
| 250100 | 10⁷ | 5000 | 3 | 1735 |
| 10⁷ | 10⁹ | 10⁵ | 4 | 3023 |
| 10⁹ | 10¹¹ | 10⁷ | 3 | 2025 |
| 10¹¹ | 2⁴²+1 | 10⁹ | 5 | 2000 |

Now F=(z²+1)/2 is an odd squarefree integer and every prime divisor q of F is 1 modulo 4. Since q already occurs in z²+1, it cannot divide any successor in X. An eligible q below N must therefore be an unused member of X. For any member q of T above N, each odd prime factor of q+1 is smaller. If such a factor is below N, it must be an unused member of X because q is outside X. Inducting over dyadic intervals generates a superset of all possible q. Start with the unused members of X. Insert each candidate q = 2ᵏd−1 up to (h²+1)/2, with d any product of distinct earlier entries, including d=1. A proper composite witness permits skipping a candidate. All ordinary prime factors of q+1 belong to an earlier dyadic interval: q is odd and an odd divisor of q+1 is at most (q+1)/2, with a power-of-two interval boundary causing no exception.

Finally enumerate products of distinct retained entries congruent to 1 modulo 4. For an actual z, F would be one such product and 2F−1 would be a square with its root in [l,h]. Across all fifteen lists, no such square occurs. The lists deliberately allow combinations whose successor subtrees overlap.

## 6. The small bases and the witness

For each of the 22,054 odd primes z ≤ 250100, the verifier factors z²+1 and closes its odd prime factors other than z under ordinary successor divisors. A repeated simple prime or excess copies of z reject 22,039 bases. The forced product ratio is already at least two for eight others. This leaves z = 3, 5, 11, 139, 181, 199, 271.

For each remaining base and each 1 ≤ m ≤ 255, the factored dyadic seed and the fixed numerator generate P exactly by successor closure. A largest missing member would divide a successor of a larger member, which has already been included. Only m=1, z=3 and P={5} satisfy the exact balance.

For m ≥ 256 the seven trees contain 14,072 states combined. The least-prime check is the one in Section 3 with z accounted for explicitly. Enumerate p+1 = 2ᵏ zʲ d and track the remaining budget of at most two factors of z. A path starting with only z and two as possible factors may consume one unit of that budget. Its contribution is bounded using its least possible prime. The dyadic factor is at most 1+2⁻²⁵⁶. The verified strict upper bound is incompatible with balance for each of the seven bases. Together with the preceding sections this leaves exactly n=90.

## Related work

Graham classified the unitary perfect numbers with squarefree odd part and developed the successor-path bound. DeBoer previously addressed the 3² family. The project has prior formal results for the 5² case and the finite range of small prime bases. This contribution uses those papers as context and checks the full square family with its own arithmetic. [Graham, 1989](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) · [DeBoer, Pi Mu Epsilon Journal](https://www.pme-math.org/journal/issues/PMEJ.Vol.9.No.9.pdf) · [Project 5² proof](https://github.com/lefttosolve2/open-math-agents/pull/12508) · [Project small-prime reduction](https://github.com/lefttosolve2/open-math-agents/blob/75653d591d675b909d3e4519bc2c2c0b5900128e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.lean)
