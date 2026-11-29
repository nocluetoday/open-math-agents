"""Verify the Lucas primality certificates of the dyadic-seed data."""
import argparse
import collections
import gzip
import json
from math import gcd, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without Python optimization so that every certificate check executes.')

def load(path):
    data=path.read_bytes()
    if path.suffix=='.gz':data=gzip.decompress(data)
    return json.loads(data)

def primes(table):
    known=set()
    for p, rows in sorted((int(p), rows) for p,rows in table.items()):
        if p==2 and not rows:
            known.add(2)
            continue
        assert p>2 and p%2 and rows
        assert len({q for q,e,a in rows})==len(rows)
        assert prod(q**e for q,e,a in rows)==p-1
        for q,e,a in rows:
            assert q in known and 0<e and 1<a<p
            assert pow(a,p-1,p)==1
            assert gcd(pow(a,(p-1)//q,p)-1,p)==1
        known.add(p)
    return known

def factors(n, permitted):
    fs={}
    for q in sorted(set(permitted)):
        if q>n:break
        e=0
        while n%q==0:
            e+=1
            n//=q
        if e:fs[q]=e
    assert n==1,('uncertified residual factor',n)
    return fs
