"""Replay PARI's ECPP certificate format using exact Python integer arithmetic.

The terminal range is below 2^64. Sorenson and Webster (2017) proved that
318665857834031151167461 is the first composite passing the first 12 prime bases.
https://doi.org/10.1090/mcom/3134
https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#primecert
"""
import json,sys
from functools import cache
from math import gcd
from pathlib import Path

@cache
def prime64(n):
    if not 2<=n<2**64:return False
    bases=(2,3,5,7,11,13,17,19,23,29,31,37)
    for p in bases:
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:s+=1;d//=2
    for a in bases:
        v=pow(a,d,n)
        if v in (1,n-1):continue
        for _ in range(1,s):
            v=v*v%n
            if v==n-1:break
        else:return False
    return True


def add(p,q,a,n):
    if p is None:return q
    if q is None:return p
    x,y=p;u,v=q
    if x==u:
        if (y+v)%n==0:return None
        if y!=v:raise ValueError('incompatible equal-x points')
        slope=(3*x*x+a)*pow(2*y,-1,n)%n
    else:
        slope=(v-y)*pow(u-x,-1,n)%n
    t=(slope*slope-x-u)%n
    return t,(slope*(x-t)-y)%n


def mul(k,p,a,n):
    result=None
    while k:
        if k&1:result=add(result,p,a,n)
        k//=2
        if k:p=add(p,p,a,n)
    return result


def check(cert):
    if isinstance(cert,int):
        assert prime64(cert);return cert
    assert isinstance(cert,list) and cert
    next_prime=None
    for n,t,s,a,point in reversed(cert):
        m=n+1-t
        assert n>3 and t*t<4*n and s>0 and m%s==0
        q=m//s
        assert (prime64(q) if next_prime is None else next_prime==q)
        # Exact rearrangement of (sqrt(q)-1)^4 > n.
        gap=q*q+6*q+1-n
        assert gap>0 and gap*gap>16*q*(q+1)**2
        x,y=point;assert 0<=x<n and 0<=y<n
        b=(y*y-x*x*x-a*x)%n
        assert gcd(4*a**3+27*b*b,n)==1
        sp=mul(s,(x,y),a,n)
        assert sp is not None and mul(q,sp,a,n) is None
        next_prime=n
    return next_prime
