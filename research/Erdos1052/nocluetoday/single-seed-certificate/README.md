# An exhaustive search for the high exponent-seven unitary perfect balance

Let `n` be unitary perfect, with 3 as its only repeated odd prime, occurring with exponent seven. Write `m` for the exponent of two in `n`. Assume `m > 0` and `2^20` divides `m`. The normalized unitary divisor sum must then equal two. The search excludes this balance in 1,283,748 cases, including both possibilities for how many seed primes are two modulo three.

`FullSeed.lean` formalizes the start state, the arithmetic classification of every possible next prime, two tail inequalities, and soundness of the finite tree checker. It imports the project's merged reduction and Mathlib. Its soundness theorem has the three standard Lean axioms. The independent Python verifier checked the supplied tree. At this revision the full tree has not been checked end to end by the Lean kernel.

## Reproduce the finite check

Run from this directory using Python 3.

```sh
python3 verify_tree.py certificate.json.gz
```

The uncompressed certificate has SHA-256 `e2427038e23161628260b35efe863f81dc7bb2c908421ef0e83770f95e4ed10d`. The verifier checks every least-prime branch, including all 1,283,747 nodes using the sharper upper bound. The largest cutoff has 68 bits. The longest recorded support has 53 primes. The verifier keeps every candidate unless an explicit proper factor or failed Fermat congruence proves it composite, or the unitary balance excludes it.

## What a node checks

The starting support contains 5, 7, 23, 137 and 547. At each node, `L` bounds the least missing prime. The children list all admissible primes below `L`. To justify that bound the verifier considers the remaining primes at or above `L`. An edge from a prime `p` selects a simple prime factor of `p + 1`, preferring a factor outside the known support. The unitary balance gives each destination at most one predecessor, so the unexplored vertices form disjoint paths.

A path whose smallest member is `q` contributes at most `(q + 1)/(q - 1)` to the normalized divisor sum. If a path ends at a known open factor, the verifier finds a lower bound on `q` for that factor, using every admissible root in the interval `[L,V)`. Paths ending only at 3 share the remaining budget of factors of 3 in the product of the successors. Roots with `q + 1` a power of two are separated geometrically. The proof treats every root above `V` through an analytic upper bound, with no upper limit on the size of the prime factors of `n`.

The original question asks whether there are finitely many unitary perfect numbers. This computation addresses the stated exponent-seven case. It uses the same unitary-balance and path lemmas as [the three-seed proof](https://github.com/lefttosolve2/open-math-agents/pull/47464).
