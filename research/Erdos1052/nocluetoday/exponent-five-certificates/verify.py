"""Verify an exponent-five support tree using integer arithmetic and explicit compositeness witnesses.

The input is a JSON tree [L,V,children]. A nonzero V certifies a classwise
path-root bound on [L,V). The path bounds proved in the exponent-five Lean checker give
its mathematical interpretation. This program uses no external libraries.
"""
import argparse
import functools
import gzip
import json
import math
from pathlib import Path

@functools.lru_cache(None)
def proper_composite(n):
    for d in (3,5,7,11,13,17,19,23,29,31,37,41):
        if d < n and n % d == 0:
            return True
    # A failed Fermat congruence or a proper gcd is a rigorous witness at
    # any input size. A number for which no witness is found stays eligible.
    for base in (2,325,9375,28178,450775,9780504,1795265022):
        d=math.gcd(base,n)
        if 1<d<n: return True
        if d==n: continue
        odd=n-1
        while not odd%2: odd//=2
        x=pow(base,odd,n)
        if x in (1,n-1):continue
        exponent=odd
        while exponent<n-1 and x!=n-1:
            previous=x
            x=x*x%n
            exponent*=2
            if x==1:
                d=math.gcd(previous-1,n)
                if 1<d<n: return True
        if exponent==n-1 and x!=1:
            assert pow(base,n-1,n)!=1
            return True
    return False

def subproducts(values,limit):
    stack=[(0,1)]
    while stack:
        start,product=stack.pop()
        yield product
        for j in range(start,len(values)):
            new=product*values[j]
            if new<=limit:stack.append((j+1,new))

def candidates(support,open_factors,spent,n,limit,S,Z,seed_modulus):
    sees_seed=seed_modulus is None or any(r%seed_modulus==1 and r%3==2 for r in support)
    for divisor in subproducts(open_factors,limit//2):
        for j in range(6-spent):
            odd=divisor * 3**j
            # All candidates satisfy n <= 2^k*odd-1 < limit, k>=1.
            ratio=(n+1+odd-1)//odd
            lo=max(1,(ratio-1).bit_length())
            hi=(limit//odd).bit_length()
            for k in range(lo,hi):
                p=(odd<<k)-1
                if spent+j==5 and not sees_seed and (p%seed_modulus!=1 or p%3!=2):continue
                if p<=3 or p in support:continue
                if 244*S*(p+1)>=486*Z*p:continue
                if proper_composite(p):continue
                yield p,divisor,j

def verify(tree, prefix, closed, seed_modulus, exponent=256):
    min_exponent=0; worst_prefix=()
    pending=[(prefix,3,tree)];nodes=sharp=0;max_bits=max_length=0
    while pending:
        support,n,(L,V,children)=pending.pop()
        nodes+=1
        if nodes%100000==0:print('verified',nodes,flush=True)
        if not (L>=n and L>=5 and (V==0 or V>=L)):
            raise ValueError(('invalid cutoffs',support,n,L,V))
        max_bits=max(max_bits,L.bit_length());max_length=max(max_length,len(support))
        S=math.prod(p+1 for p in support);Z=math.prod(support)
        v=S;spent=0
        while v%3==0:spent+=1;v//=3
        assert spent<=5
        open_factors=[p for p in support if p not in closed and all((q+1)%p for q in support)]
        actual=set();floors=dict.fromkeys(open_factors,V);floor3=floor2=V
        for p,d,j in candidates(support,open_factors,spent,n,max(L,V),S,Z,seed_modulus):
            if p<L: actual.add(p)
            elif d==1 and j==0:floor2=min(floor2,p)
            elif d==1:floor3=min(floor3,p)
            else:
                for c in open_factors:
                    if (p+1)%c==0:floors[c]=min(floors[c],p)
        if actual!=set(map(int,children)):
            raise ValueError(('incomplete children',support,n,L,sorted(actual.symmetric_difference(map(int,children)))[:12]))
        left=244*S;right=2*243*Z
        if V:
            sharp+=1
            remaining=5-spent
            assert remaining>=0
            for weight in [*floors.values(),*([floor3]*remaining)]:
                left*=weight+1;right*=weight-1
            left*=floor2+1;right*=floor2-3
        else:
            count=5-spent+len(open_factors)
            left*=(L+1)**(count+1);right*=(L-1)**count*(L-3)
        if (2**exponent+1)*left>=2**exponent*right:raise ValueError(('tail estimate fails',support,n,L,V))
        needed=(left//(right-left)).bit_length()
        if needed>min_exponent:min_exponent=needed;worst_prefix=support
        for k,child in children.items():
            p=int(k);pending.append(((p,)+support,p+1,child))
    return dict(nodes=nodes,sharp_nodes=sharp,max_cutoff_bits=max_bits,max_support_length=max_length,
                min_exponent=min_exponent, worst_prefix=list(worst_prefix), distinct_composite_tests=proper_composite.cache_info().currsize)

if __name__=='__main__':
    from verify_small import load,primes,small,fixed
    if not __debug__:raise RuntimeError('Run with Python assertions enabled.')
    base=Path(__file__).resolve().parent
    def data(name):return load(base/(name+'.json.gz'))
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--unrestricted',action='store_true',help='also verify the 647,362-state uniform gap for arbitrary admissible supports')
    args=parser.parse_args()
    known=primes(data('primality'))
    print('Verified',len(known),'recursive primality certificates')
    print('Excluded',small(data('small'),known),'small exponents by the exact balance')
    levels=fixed(data('levels'),known)
    for name,prefix,closed,modulus in [
        ('high',(31,61),{61},1024),
        *((f't{t}',tuple(sorted(levels[t][0])),levels[t][1],None) for t in range(1,5)),
    ]:
        proper_composite.cache_clear()
        result=verify(data(name),prefix,closed,modulus)
        print(name,result['nodes'],'states verified',flush=True)
    if args.unrestricted:
        proper_composite.cache_clear()
        result=verify(data('unrestricted'),(31,61),{61},None,exponent=118)
        assert result['nodes']==647362 and result['min_exponent']==118
        print('Unrestricted support gap verified at exponent 118 over',result['nodes'],'states')
