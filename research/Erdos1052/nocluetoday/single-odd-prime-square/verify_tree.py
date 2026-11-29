"""Verify a single prime-square support tree using integer arithmetic and explicit compositeness witnesses.

The input is a JSON tree [L,V,children]. A nonzero V certifies a classwise
path-root bound on [L,V). The path bounds proved by the successor-path estimates give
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

def candidates(support,open_factors,spent,n,limit,S,Z,z):
    kernel = z*z if z else 1
    numerator = kernel+1 if z else 1
    budget=2 if z else 0
    for divisor in subproducts(open_factors,limit//2):
        for j in range(1+budget-spent):
            odd=divisor * (z or 1)**j
            # All candidates satisfy n <= 2^k*odd-1 < limit, k>=1.
            ratio=(n+1+odd-1)//odd
            lo=max(1,(ratio-1).bit_length())
            hi=(limit//odd).bit_length()
            for k in range(lo,hi):
                p=(odd<<k)-1
                if p<3 or p==z or p in support:continue
                if numerator*S*(p+1)>=2*kernel*Z*p:continue
                if proper_composite(p):continue
                yield p,divisor,j

def verify(tree, prefix, closed, z, exponent=256):
    budget=2 if z else 0
    kernel = z*z if z else 1
    numerator = kernel+1 if z else 1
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
        while z and v%z==0:spent+=1;v//=z
        assert spent<=budget
        open_factors=[p for p in support if p not in closed and all((q+1)%p for q in support)]
        actual=set();floors=dict.fromkeys(open_factors,V);floor5=floor2=V
        for p,d,j in candidates(support,open_factors,spent,n,max(L,V),S,Z,z):
            if p<L: actual.add(p)
            elif d==1 and j==0:floor2=min(floor2,p)
            elif d==1:floor5=min(floor5,p)
            else:
                for c in open_factors:
                    if (p+1)%c==0:floors[c]=min(floors[c],p)
        if actual!=set(map(int,children)):
            raise ValueError(('incomplete children',support,n,L,sorted(actual.symmetric_difference(map(int,children)))[:12]))
        left=numerator*S;right=2*kernel*Z
        if V:
            sharp+=1
            remaining=budget-spent
            assert remaining>=0
            for weight in [*floors.values(),*([floor5]*remaining)]:
                left*=weight+1;right*=weight-1
            left*=floor2+1;right*=floor2-3
        else:
            count=budget-spent+len(open_factors)
            left*=(L+1)**(count+1);right*=(L-1)**count*(L-3)
        if (2**exponent+1)*left>=2**exponent*right:raise ValueError(('tail estimate fails',support,n,L,V))
        needed=(left//(right-left)).bit_length()
        if needed>min_exponent:min_exponent=needed;worst_prefix=support
        for k,child in children.items():
            p=int(k);pending.append(((p,)+support,p+1,child))
    return dict(nodes=nodes,sharp_nodes=sharp,max_cutoff_bits=max_bits,max_support_length=max_length,
                min_exponent=min_exponent, worst_prefix=list(worst_prefix), distinct_composite_tests=proper_composite.cache_info().currsize)
