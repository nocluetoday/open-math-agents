"""Enumerate admissible intersections of the pure support with a finite prime interval."""
from math import isqrt, prod

from verify_tree import proper_composite

def subsets(atoms, cap, start=0, value=1, occupied=0):
    """Enumerate unordered odd products, respecting disjoint source labels."""
    yield value, occupied
    for i in range(start, len(atoms)):
        p, roots = atoms[i]
        if p * value > cap:
            break
        if roots & occupied == 0:
            yield from subsets(atoms, cap, i + 1, value * p, occupied | roots)


def weights_below(prefix, lower, upper):
    available = [q for q in prefix if all((p+1) % q for p in prefix)]
    ratio_num, ratio_den = prod(q+1 for q in prefix), prod(prefix)
    # Every unused prime has its own label. Distinct subsets have distinct products.
    anchors = sorted((q, 1 << i) for i, q in enumerate(available))
    possibilities = []
    for d, labels in subsets(anchors, upper // 2):
        w = 2*d
        while w <= upper:
            p = w-1
            if (p >= max(lower, 3) and p not in prefix and
                    ratio_num*(p+1) < 2*ratio_den*p and not proper_composite(p)):
                possibilities.append((p, labels))
            w *= 2
    return anchors, sorted(possibilities)


def admissible_prefixes(low_z, cutoff):
    """Return every possible intersection of P0 with the primes below cutoff."""
    numerator = low_z*low_z+1
    denominator = low_z*(low_z-5)
    frontier, prefixes = [((), 3)], []
    while frontier:
        prefix, minimum = frontier.pop()
        top = 16*cutoff
        anchors, possibilities = weights_below(prefix, minimum, top)
        s, t = prod(p+1 for p in prefix), prod(prefix)
        def tail_too_small(floor):
            if floor < 5:
                return False
            starts = [top] * len(anchors)
            mersenne = top
            for p, labels in possibilities:
                if p < floor:
                    continue
                if not labels:
                    mersenne = min(mersenne, p)
                for i, (_, mask) in enumerate(anchors):
                    if mask & labels:
                        starts[i] = min(starts[i], p)
            left = numerator*s*(mersenne+1)*prod(p+1 for p in starts)
            right = 2*denominator*t*(mersenne-3)*prod(p-1 for p in starts)
            return left < right
        if tail_too_small(minimum):
            continue
        if not tail_too_small(cutoff):
            prefixes.append(tuple(sorted(prefix)))
        for p, _ in possibilities:
            if p >= cutoff:
                break
            frontier.append(((p,) + prefix, p+1))
    assert len(prefixes) == len(set(prefixes))
    return sorted(prefixes)
