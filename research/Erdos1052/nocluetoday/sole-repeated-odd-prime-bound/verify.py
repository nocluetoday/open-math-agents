"""Certify that the sole repeated odd prime of a unitary perfect number is below 2100."""
from collections import Counter
from math import prod
from pathlib import Path
from shutil import which
import subprocess
from tempfile import TemporaryDirectory

from prefixes import admissible_prefixes
from verify_small import factors, load, primes
from verify_tree import verify as verify_pure
from verify_unlimited import verify_unlimited

HERE = Path(__file__).resolve().parent
BOUND = 5_500_000_000_000
START = (3, 5, 7, 19, 31, 223)
SMALL_LEVEL = (17, 257, 65537, 641, 67280421310721, 59649589127497217,
               1238926361552897, 2424833, 45592577, 974849, 114689, 2710954639361)


def data(name):
    return load(HERE / (name + ".json.gz"))


def high_fermat_divisors():
    """Check every remaining residue class by exact modular arithmetic."""
    compiler = which("c++") or which("clang++") or which("g++")
    if not compiler:
        raise RuntimeError("A C++17 compiler with unsigned 128-bit integer support is required.")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "fermat_scan"
        subprocess.run([compiler, "-std=c++17", "-O3", str(HERE/"fermat_scan.cpp"), "-o", str(exe)], check=True)
        rows = subprocess.check_output([str(exe)], text=True).splitlines()
    levels = {int(line.split()[1].rstrip(",")) for line in rows if line.startswith("level ")}
    assert levels == set(range(14,42))
    hits = [(int(k),int(z)) for line in rows if line.startswith("HIT ") for _,k,z in [line.split()]]
    assert all(14 <= k <= 41 and 2100 <= z <= BOUND and z % 3 == 2 and
               (z-1) % 2**(k+1) == 0 and pow(2,2**k,z) == z-1 for k,z in hits)
    return hits


def closure(seed_factors, initial, z, known, lookup):
    counts = Counter(seed_factors)
    support = set(initial) | (set(seed_factors)-{2,z})
    queue = sorted(support)
    for p in queue:
        assert p in known
        fs = lookup(p+1)
        counts.update(fs)
        for q in fs:
            if q not in (2,z) and q not in support:
                support.add(q)
                queue.append(q)
    return counts


def collision(counts,z):
    return any(q not in (2,z) and e >= 2 for q,e in counts.items())


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    known = primes(data("primality"))
    assert set(START) <= known
    table = {int(n):{int(p):e for p,e in fs.items()} for n,fs in data("factors").items()}
    for n,fs in table.items():
        assert set(fs)<=known and all(isinstance(e,int) and e>0 for e in fs.values())
        assert prod(q**e for q,e in fs.items()) == n
    assert (BOUND**2+1)*2**40 < BOUND*(BOUND-5)*(2**40+1)
    gap = verify_pure(data("pure"),(),set(),0,40)
    assert gap["nodes"] == 148
    first = admissible_prefixes(2100,200)
    second = admissible_prefixes(65537,5000)
    assert first and all({3,5} <= set(X) for X in first)
    assert second and all(set(START) <= set(X) for X in second)
    print(f"Pure gap checked at {gap['nodes']} states; necessary prefixes checked in {len(first)} and {len(second)} branches.",flush=True)

    pairs = []
    for k,q in enumerate(SMALL_LEVEL,2):
        assert q in known and q%3==2 and pow(2,2**k,q)==q-1
        if 2100 <= q <= BOUND:
            pairs.append((k,q))
    pairs += high_fermat_divisors()
    assert len(pairs) == 11 and min(z for k,z in pairs) == 65537
    assert all(z in known for k,z in pairs)
    small = data("small")
    total = 0
    for k,z in pairs:
        counts = closure(table[z*z+1],(),z,known,table.__getitem__)
        assert collision(counts,z), ("square",z)
        emin = 4
        if z == 65537:
            assert 17 in known and (z**4+1)%17==0 and (17+1)%9==0
            emin = 5
        for m in range(2**k,256,2**(k+1)):
            row = small[str(m)]
            fs = {int(q):e for q,e in row["seeds"].items()}
            assert set(fs)<=known and fs == factors(2**m+1,fs)
            permitted = set(row["P"]) | set(START) | {2,z}
            assert permitted <= known
            counts = closure(fs,START,z,known,lambda n:factors(n,permitted))
            assert collision(counts,z) or 1+counts[2] > m+1, ("small",z,m)
        count = verify_unlimited(z,emin,data(str(z)),START)
        total += count
        print(f"Fermat level {k}, z={z}: small exponents and {count} unrestricted-source states checked.",flush=True)
    print(f"All {len(pairs)} possible large bases excluded; {total} fixed-base tree states.",flush=True)


if __name__ == "__main__":
    main()
