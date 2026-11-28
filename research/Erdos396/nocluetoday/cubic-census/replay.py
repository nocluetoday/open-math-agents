"""Reproduce the certified cubic-family search in a temporary directory."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
FAMILIES = [(169, 0, 120), (91, 30, 60), (589, 420, 840), (49, 0, 24), (43, 6, 12),
            (61, 12, 24), (79, 0, 30), (181, 60, 120), (229, 60, 120), (49, 0, 15)]

def first_x(a, b, m, target):
    lo, hi = 0, 100_000_000
    while lo < hi:
        mid = (lo + hi) // 2
        if mid**3 - a*mid - b >= m*target:
            hi = mid
        else:
            lo = mid + 1
    return lo

def planned_chunks():
    for a, b, m in FAMILIES:
        first = first_x(a, b, m, 20_021_368_432_952_099)
        stop = first_x(a, b, m, (1 << 63) - 40)
        for begin in range(first, stop, 120000):
            yield [a, b, m, begin, min(stop, begin+120000)]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--chunk', type=int, help='replay just this zero-based manifest row')
    args = parser.parse_args()
    with (BASE / 'manifest.csv').open() as file:
        rows = list(csv.DictReader(file))
    chunks = list(planned_chunks())
    if chunks != [[int(row[k]) for k in ('A','B','M','begin','end')] for row in rows]:
        raise ValueError('manifest does not exactly cover the specified domains')
    selected = range(len(rows)) if args.chunk is None else [args.chunk]
    if args.chunk is not None and not 0 <= args.chunk < len(rows):
        parser.error('--chunk is outside the manifest')
    total = 0
    with tempfile.TemporaryDirectory() as name:
        build = Path(name)
        for program in ('cubic_search', 'verify_cubic'):
            subprocess.run(['c++', '-std=c++20', '-O3', str(BASE / (program+'.cpp')),
                            '-o', str(build / program)], check=True)
        prefix = build / 'chunk'
        for index in selected:
            row = rows[index]
            params = [str(number) for number in chunks[index]]
            subprocess.run([str(build/'cubic_search'), *params, str(prefix), 'cubic', '1'], check=True)
            stats = json.loads(prefix.with_suffix('.json').read_text())
            if stats['hits'] or stats['windows'] != int(row['windows']) or stats['parameters'] != int(row['parameters']):
                raise ValueError(f'count mismatch in row {index}')
            path = prefix.with_suffix('.bin')
            if sys.byteorder == 'little' and hashlib.sha256(path.read_bytes()).hexdigest() != row['sha256']:
                raise ValueError(f'certificate hash mismatch in row {index}')
            result = subprocess.run([str(build/'verify_cubic'), *params, str(path), 'cubic'],
                                    text=True, capture_output=True, check=True)
            if not result.stdout.startswith(f"{stats['windows']} window certificates verified;"):
                raise ValueError(f'certificate count mismatch in row {index}')
            total += stats['windows']
    print(f'{total:,} window tests replayed and independently verified.')

if __name__ == '__main__':
    main()
