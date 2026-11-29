"""Verify the 255 exact closures and the low Fermat-level forced supports."""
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

def small(rows, known):
    assert set(rows)=={str(m) for m in range(1,256)}
    for m in range(1,256):
        row=rows[str(m)]
        ps=set(row['P'])
        seed={int(p):e for p,e in row['seeds'].items()}
        assert ps<=known and set(seed)<=known
        assert seed==factors(2**m+1,seed)
        observed={61,*(q for q in seed if q>3)}
        queue=list(observed)
        for p in queue:
            for q in factors(p+1,{2,3}|ps):
                if q>3 and q not in observed:
                    observed.add(q)
                    queue.append(q)
        assert observed==ps
        left=(2**m+1)*244*prod(p+1 for p in ps)
        right=2**(m+1)*243*prod(ps)
        assert left!=right,m
    return len(rows)

def fixed(rows,known):
    results={}
    for t in range(1,9):
        row=rows[str(t)]
        seeds=set(row['seeds'])
        ps=set(row['support'])
        assert (ps|seeds)<=known
        assert all(q>3 and pow(2,1<<t,q)==q-1 for q in seeds)
        observed={61}|seeds
        queue=list(observed)
        sources={}
        threes=0
        contradiction=False
        for p in queue:
            fs=factors(p+1,{2,3}|ps)
            threes+=fs.get(3,0)
            for q,e in fs.items():
                if q<=3:continue
                if e>1 or q in seeds or q==61 or q in sources:contradiction=True
                sources[q]=p
                if q not in observed:observed.add(q);queue.append(q)
        assert observed==ps
        contradiction |= threes>5 or 244*prod(p+1 for p in ps)>=486*prod(ps)
        if t>=5:assert contradiction,(t,seeds,ps,threes)
        else:assert seeds=={(1<<(1<<t))+1}
        results[t]=(ps,seeds|{61})
    return results
