# A sole repeated odd prime in a unitary perfect number is below 2100

**Theorem.** If exactly one odd prime $z$ divides a unitary perfect number more than once, then $z<2100$. Its exponent $e\ge2$, the exponent $m$ of two, and the number of simple odd primes are unrestricted. This computer-assisted proof combines a project theorem with exact finite searches. The general finiteness problem remains open.

Run `python3 -B verify.py` with Python 3 and a C++17 compiler (GCC or Clang with unsigned 128-bit integers). The program rebuilds the Fermat scan in a temporary directory and uses Python integers for the successor certificates.

## A uniform upper bound and necessary small primes

Let $P$ be the set of simple odd primes dividing $n$ and put $R(X)=\prod_{p\in X}(p+1)/p$. An odd $n$ with two or more prime powers has unitary-divisor sum divisible by four, whereas $2n$ is two modulo four. An odd prime power has unitary-divisor sum $n+1<2n$. Thus $m\ge1$, and the balance equation gives

$$
 (1+2^{-m})(1+z^{-e})R(P)=2.
$$

Orient an edge from $q$ to $p$ in $P$ when $q\mid p+1$. A simple $q$ has at most one outgoing edge because its total valuation in the balance is one. Edges increase, since $p\ge2q-1$. Delete the chains beginning at primes $r$ with $z\mid r+1$. In the remaining set $T$, every odd prime divisor of a successor belongs to $T$ and occurs at most once in the joint successor product. Indeed, if it had been deleted, its outgoing edge would also have deleted the prime whose successor it divides.

A chain rooted at $r$ contributes at most $(r+1)/(r-1)$ to $R(P)$ by telescoping. Write each root as $r+1=2^kz^jd$, where $k,j\ge1$ and $d$ is a squarefree divisor of the product of $P$. The triple determines $r$. Summing over all triples gives

$$
 \sum_{z\mid r+1}\frac2{r+1}\le\frac{2R(P)}{z-1}<\frac4{z-1}.
$$

Multiplication over all rooted chains can overcount a shared suffix. Since all factors exceed one and $\prod_i(1-x_i)\ge1-\sum_i x_i$ for $0\le x_i\le1$, the removed ratio is at most $(z-1)/(z-5)$ for $z>5$.

Also $z\le2^m+1$. Otherwise $z^e\prod_{p>z}p$ divides $(z^e+1)\prod_{p>z}(p+1)$, since each prime on the left exceeds the dyadic seed and every successor of a smaller odd prime. The divisor is odd. Dividing each even factor on the right by two gives a positive integer smaller than the divisor. Thus

$$
 2\le R(T)f(z),\qquad f(z)=\frac{z^2+1}{z(z-5)}=(1+z^{-2})(1-5/z)^{-1}.
$$

The function decreases for $z>5$. The 148-state pure successor certificate gives $(1+2^{-40})R(T)<2$. The exact inequality $f(5500000000000)<1+2^{-40}$ bounds $z$ below that number. The same least-missing-prime search, using $2\le R(T)f(l)$ for $z\ge l$, enumerates the possible intersections $T\cap[3,N)$. At $l=2100,N=200$, all eight prefixes contain 3 and 5. At $l=65537,N=5000$, all three contain 3, 5, 7, 19, 31, and 223. The verifier reproduces both lists. [Derivation of the pure gap, interval pruning and path estimates](https://github.com/nocluetoday/open-math-agents/tree/ca46e9382dc34e979dfc1572db5015c35fae6a21/research/Erdos1052/nocluetoday/single-odd-prime-square)

## From an arbitrary large prime to eleven candidates

Suppose $z\ge2100$. The project's sparse-prime theorem applies to the exceptional set $\{z\}$, since $(z+1)/(z-3)\le2101/2097$. Its conclusion $m\le9$ would contradict $z\le2^m+1$. The exceptional case must therefore hold. In particular $4\mid m$, $z\equiv2\pmod3$, $z\mid2^m+1$, and $e$ is even. [Project sparse-prime theorem](https://github.com/lefttosolve2/open-math-agents/blob/75653d591d675b909d3e4519bc2c2c0b5900128e/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean#L1598-L1621)

Write $k=v_2(m)\ge2$. The Fermat number $F_k=2^{2^k}+1$ divides $2^m+1$. Since $F_k\equiv2\pmod3$, it has a prime factor $q\equiv2\pmod3$. Such a factor is $z$ or is simple. The only simple prime of this residue class is 5, because the simple prime 3 already occurs in $5+1$. Five does not divide $F_k$ for $k\ge2$. Thus every prime divisor of $F_k$ that is two modulo three equals $z$.

The order of two modulo $z$ is $2^{k+1}$. Hence $2^{k+1}\mid z-1$ and $k\le41$. For $2\le k\le13$ the verifier checks one explicit prime factor of $F_k$ equal to two modulo three, using Lucas primality and modular powering. For $14\le k\le41$ it scans every integer $z\le5.5\cdot10^{12}$ with $z\equiv1\pmod{2^{k+1}}$ and $z\equiv2\pmod3$, omitting numbers with small proper divisors. Repeated modular squaring tests $2^{2^k}\equiv-1\pmod z$. Any composite that passes survives the scan. [Source of small-level factor candidates](https://www.fermatsearch.org/factors/faclist.php)

| $k$ | $z$ | $k$ | $z$ |
|---:|---:|---:|---:|
| 4 | 65537 | 18 | 13631489 |
| 9 | 2424833 | 19 | 70525124609 |
| 10 | 45592577 | 21 | 4485296422913 |
| 11 | 974849 | 23 | 167772161 |
| 12 | 114689 | 36 | 2748779069441 |
| 13 | 2710954639361 | | |

## Excluding the eleven candidates

For $e=2$, factoring $z^2+1$ and successively factoring the successors of forced simple primes repeats a simple prime for every base. The verifier checks prime certificates and full products. At $z=65537,e=4$, the forced prime 17 has successor 18, divisible by $3^2$. Thus $e\ge4$ suffices in the remaining search, with $e\ge5$ at 65537.

For $m<256$ only $k=4,z=65537$ is possible. For each of the eight relevant exponents, adjoin the prime factors of $2^m+1$ to the six necessary simple primes and close under successors, stopping at 2 and $z$. At $m=16$ the 2-adic valuation used exceeds $m+1$. Every other case repeats a simple prime.

For $m\ge256$ use a tree of sets $X\subseteq P$ beginning with the six necessary primes. The smallest missing $p$ has $p+1=2^kz^jd$, with $k\ge1,j\ge0$, and $d$ a product of distinct members of $X$ unused in its successors. Indeed all ordinary factors of $p+1$ are smaller than $p$. The checker recomputes the children below the recorded cutoff and checks the tail estimate at each node. It retains any number whose compositeness it cannot certify.

For the tail, give each remaining prime a smaller parent among its remaining successor factors when possible. No simple factor can have two larger children. A root with an ordinary successor divisor in $X$ consumes one unused member of $X$, so one chain bound per such member suffices. The other roots have the form $p=2^kz^j-1$. Mersenne roots ($j=0$) above a lower bound $L>3$ contribute at most $(L+1)/(L-3)$, by summing $2/(p+1)$ over their possible exponents.

For $j\ge1$, take $J$ maximal with $2z^J-1<L$, allowing $J=0$. For each $1\le j\le J$, summing $2/(2^kz^j)$ over $2^kz^j\ge L+1$ gives at most $4/(L+1)$. All $j>J$ together give at most $2/(z^J(z-1))$. The corresponding product of chain bounds is at most

$$
 \left(\frac{L+1}{L-3}\right)^J
 \frac{z^J(z-1)}{z^J(z-1)-2}.
$$

A node may sharpen this estimate by enumerating eligible roots below a second cutoff and applying the formula beyond it. All comparisons use integer cross-multiplication, with the prefactor bounded by $(1+2^{-256})(1+z^{-e_{\min}})$. Every tail lies strictly below two. The replay checks 2,928 fixed-base states and excludes all eleven bases.
