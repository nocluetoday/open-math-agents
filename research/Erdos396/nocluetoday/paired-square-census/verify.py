"""Recompute all paired-square endpoints and check each stored divisibility obstruction."""
import csv
import gzip
import itertools
import json
from pathlib import Path

from check_ecpp import check
from pairs import enumerate_pair

ROOT = Path(__file__).resolve().parent

def valuation(n, p):
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent

def supply(n, p):
    count = carry = 0
    while n:
        n, digit = divmod(n, p)
        carry = (2 * digit + carry) // p
        count += carry
    return count

def main():
    with (ROOT / 'forms.csv').open() as file:
        forms = [tuple(map(int, row)) for row in csv.reader(file)]
    endpoints = set()
    pair_count = incidences = 0
    for left, right in itertools.combinations(forms, 2):
        if (left[2] | right[2]).bit_count() < 10:
            continue
        values = enumerate_pair(left, right, 10**90)
        endpoints.update(values)
        incidences += len(values)
        pair_count += 1
    assert (len(forms), pair_count, incidences, len(endpoints)) == (115, 1594, 62774, 61212)
    with gzip.open(ROOT / 'certificates.jsonl.gz', 'rt') as file:
        primes = {check(json.loads(line)) for line in file}
    assert len(primes) == 29534
    seen = set()
    with gzip.open(ROOT / 'obstructions.tsv.gz', 'rt') as file:
        for row in csv.DictReader(file, delimiter='\t'):
            n, i, p, need, have = (int(row[k]) for k in ('n', 'offset', 'prime', 'demand', 'supply'))
            assert n in endpoints and n not in seen and p in primes
            assert 0 <= i < 18 and (n - i) % p == 0
            assert sum(valuation(n - j, p) for j in range(18)) == need
            assert supply(n, p) == have and need > have
            seen.add(n)
    assert seen == endpoints
    print(f'{len(seen):,} distinct endpoints excluded across {pair_count:,} pairs. '
          f'All {len(primes):,} prime certificates and all valuation comparisons passed.')

if __name__ == '__main__':
    main()
