"""Verify the four ranges above 250100 by forward and inverse successor enumeration."""
from math import isqrt, prod

from verify_tree import proper_composite

BANDS = (
    (250100, 10**7, 5000),
    (10**7, 10**9, 10**5),
    (10**9, 10**11, 10**7),
    (10**11, 2**42 + 1, 10**9),
)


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
    numerator = low_z*(low_z*low_z+1)
    denominator = (low_z-1)**3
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


def subproducts(numbers, limit, start=0, value=1):
    """Enumerate every squarefree subproduct in range, including one."""
    yield value
    for i in range(start, len(numbers)):
        p = numbers[i]
        if value*p > limit:
            break
        yield from subproducts(numbers, limit, i+1, value*p)


def inverse(prefix, cutoff, low_z, high_z):
    """Build a superset of the possible prime factors of (z²+1)/2."""
    bound = (high_z*high_z + 1)//2
    known = {p for p in prefix if all((q+1)%p for q in prefix)}
    for bit in range(cutoff.bit_length(), bound.bit_length()+1):
        lo = max(cutoff, 1 << (bit-1))
        hi = min(bound, (1 << bit)-1)
        previous = sorted(known)
        for d in subproducts(previous, (hi+1)//2):
            first = max(1, (lo//d).bit_length())
            for k in range(first, ((hi+1)//d).bit_length()):
                q = (d << k) - 1
                if lo <= q <= hi and not proper_composite(q):
                    known.add(q)
    # -1 is a square modulo each odd prime dividing z²+1.
    tops = sorted(q for q in known if q % 4 == 1)
    possible = set()
    for f in subproducts(tops, bound):
        z = isqrt(2*f-1)
        if low_z <= z <= high_z and z*z == 2*f-1:
            possible.add(z)
    return possible, len(known)


def verify_large_bases(load):
    from verify import forced_core, sieve
    threshold = BANDS[-1][1]
    assert threshold*(threshold**2+1)*2**40 < (threshold-1)**3*(2**40+1)
    for lo, hi, cutoff in BANDS:
        prefixes = admissible_prefixes(lo, cutoff)
        candidates = []
        total = 0
        for prefix in prefixes:
            hits, size = inverse(prefix, cutoff, lo, hi)
            candidates.extend(hits)
            total += size
        assert not candidates, candidates
        print(f"{lo} to {hi}: {len(prefixes)} possible prefixes, {total} inverse entries, no ordinary base.", flush=True)
    # Check the remaining Mersenne bases using their own successor multiplicities.
    mersenne = [2**k-1 for k in range(2,threshold.bit_length()+1)
                if BANDS[0][0] <= 2**k-1 <= threshold and not proper_composite(2**k-1)]
    assert mersenne == [524287, 2147483647]
    raw = load("mersenne-factors")
    table = {int(n): {int(p):e for p,e in fs.items()} for n,fs in raw.items()}
    qs = {q for fs in table.values() for q in fs}
    trial = sieve(isqrt(max(qs)))
    for q in qs:
        assert q >= 2 and all(q % d for d in trial if d*d <= q)
    for n, fs in table.items():
        assert all(e > 0 for e in fs.values()) and prod(q**e for q,e in fs.items()) == n
    for z in mersenne:
        _, _, count = forced_core(z, table)
        assert count[5] >= 2
    print("Both exceptional Mersenne bases excluded by repeated factors of 5.", flush=True)
