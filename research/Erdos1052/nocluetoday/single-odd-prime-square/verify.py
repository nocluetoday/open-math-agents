"""Classify a sole repeated odd prime square using complete successor searches."""
from collections import Counter
from itertools import takewhile
from math import isqrt, prod
from pathlib import Path

from verify_small import factors, load, primes
from verify_tree import proper_composite, verify

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def sieve(limit):
    table = bytearray([1]) * (limit + 1)
    table[0:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if table[q]:
            table[q * q : limit + 1 : q] = bytes((limit - q * q) // q + 1)
    return [q for q, prime in enumerate(table) if prime]


def verified_factor_table(raw, trial_primes):
    rows = {int(n): {int(p): e for p, e in fs.items()} for n, fs in raw.items()}
    all_primes = {p for row in rows.values() for p in row}
    for p in all_primes:
        assert 2 <= p <= 250100**2 + 1
        assert all(p % q for q in takewhile(lambda q: q * q <= p, trial_primes)), p
    for n, fs in rows.items():
        assert all(isinstance(e, int) and e > 0 for e in fs.values())
        assert prod(q**e for q, e in fs.items()) == n
    return rows


def forced_core(z, table):
    seed = table[z * z + 1]
    external = set(seed) - {2, z}
    counts = Counter(seed)
    seen = external.copy()
    queue = sorted(seen)
    for p in queue:
        fs = table[p + 1]
        counts.update(fs)
        for q in fs:
            if q not in (2, z) and q not in seen:
                seen.add(q)
                queue.append(q)
    return sorted(seen), external, counts


def small_support(z, m, row, known, core, table):
    seed = {int(q): e for q, e in row["seeds"].items()}
    assert set(seed) <= known and seed == factors(2**m + 1, seed)
    candidates = set(row["P"])
    assert candidates <= known
    candidates.update(core)
    candidates.update([2, 3, 5, z])
    seen = set(core) | (set(seed) - {2, z})
    queue = sorted(seen)
    for p in queue:
        fs = table.get(p + 1)
        if fs is None:
            fs = factors(p + 1, candidates)
        for q in fs:
            if q not in (2, z) and q not in seen:
                seen.add(q)
                queue.append(q)
    return seen


def main():
    here = Path(__file__).resolve().parent
    def data(name):
        return load(here / (name + ".json.gz"))

    candidates = sieve(250100)
    table = verified_factor_table(data("factors"), candidates)
    table.update({10: {2: 1, 5: 1}, 26: {2: 1, 13: 1}})
    small = data("small")
    assert set(small) == {str(m) for m in range(1, 256)}
    known = primes(data("primality"))
    counts = Counter()
    survivors = []
    total_states = 0
    for z in candidates:
        if z < 3:
            continue
        core, closed, spent = forced_core(z, table)
        if any(e > (2 if q == z else 1) for q, e in spent.items() if q != 2):
            counts["collision"] += 1
            continue
        if (z * z + 1) * prod(p + 1 for p in core) >= 2 * z * z * prod(core):
            counts["overshoot"] += 1
            continue
        proper_composite.cache_clear()
        stats = verify(data(str(z)), tuple(core), closed, z)
        total_states += stats["nodes"]
        for m in range(1, 256):
            P = small_support(z, m, small[str(m)], known, core, table)
            if (2**m + 1) * (z*z + 1) * prod(p+1 for p in P) == 2**(m+1) * z*z * prod(P):
                survivors.append((z, m, sorted(P)))
        counts["tree"] += 1
        print(f"z = {z}: {stats['nodes']} high states and 255 exact positive small exponents", flush=True)
    assert survivors == [(3, 1, [5])], survivors
    assert 2 * 3**2 * 5 == 90
    assert counts == {"collision": 22039, "overshoot": 8, "tree": 7}
    assert total_states == 14072
    print("22,054 odd primes through 250100 checked. Sole survivor n = 90.", dict(counts), flush=True)
    gap = verify(data("pure"), (), set(), 0, 40)
    assert gap["nodes"] == 148 and gap["min_exponent"] == 40
    print("Pure successor gap verified at all 148 states.", flush=True)
    from bands import verify_large_bases
    verify_large_bases(data)



if __name__ == "__main__":
    main()
