"""Replay a least-missing-prime proof permitting every power of the exceptional prime."""
from math import prod
from verify_tree import proper_composite, subproducts


def root_tail(z, floor):
    """Integer numerator and denominator bounding all roots 2^k z^j-1, j>=1."""
    power = 1
    low_classes = 0
    while 2 * z * power - 1 < floor:
        power *= z
        low_classes += 1
    return ((floor+1)**low_classes * power * (z-1),
            (floor-3)**low_classes * (power*(z-1)-2))


def candidates(z, support, minimum, ceiling, S, Z):
    open_primes = sorted(q for q in support if all((p+1) % q for p in support))
    rows = []
    for d in subproducts(open_primes, ceiling // 2):
        power = 1
        while 2*power*d <= ceiling:
            odd = power*d
            # minimum <= 2^k*odd-1 < ceiling
            k = max(1, (minimum//odd).bit_length())
            w = odd << k
            while w <= ceiling:
                p = w-1
                if (p >= 3 and p != z and p not in support and
                        S*(p+1) < 2*Z*p and not proper_composite(p)):
                    rows.append((p, d, power))
                w *= 2
            power *= z
    return open_primes, rows


def verify_unlimited(z, emin, tree, initial):
    stack = [(frozenset(initial), 3, tree)]
    counter = 0
    while stack:
        support, minimum, (cutoff, bound, children) = stack.pop()
        counter += 1
        assert cutoff >= max(5,minimum)
        assert bound == 0 or bound >= cutoff
        S = prod(p+1 for p in support)
        Z = prod(support)
        available, entries = candidates(z, support, minimum, max(cutoff,bound), S, Z)
        wanted = {p for p,_,_ in entries if p < cutoff}
        assert wanted == set(map(int,children)), (z,minimum,cutoff,wanted ^ set(map(int,children)))
        if bound:
            regular = {q:bound for q in available}
            mersenne = bound
            special = set()
            for p,d,power in entries:
                if p < cutoff:
                    continue
                if d == 1:
                    if power == 1:
                        mersenne = min(mersenne,p)
                    else:
                        special.add(p)
                else:
                    for q in regular:
                        if d%q==0:
                            regular[q] = min(regular[q],p)
            tail_n,tail_d = root_tail(z,bound)
            weights = list(regular.values()) + list(special)
        else:
            mersenne = cutoff
            weights = [cutoff]*len(available)
            tail_n,tail_d = root_tail(z,cutoff)
        left = (2**256+1)*(z**emin+1)*S*(mersenne+1)*tail_n*prod(w+1 for w in weights)
        right = 2**257*z**emin*Z*(mersenne-3)*tail_d*prod(w-1 for w in weights)
        assert left < right, (z,minimum,cutoff)
        for text, child in children.items():
            p=int(text)
            stack.append((support | {p},p+1,child))
    return counter
