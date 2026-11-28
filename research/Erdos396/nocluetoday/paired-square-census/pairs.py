"""Bounded census for pairs of affine-square profiles. Each norm has negative right-hand side."""
from math import gcd,isqrt

def parameters(p,q):
    m,c,_=p;mm,cc,_=q
    if c*mm<cc*m: return parameters(q,p)
    g=gcd(m,mm);r=m//g;s=mm//g
    prod=r*s;scale=1
    i=2
    while i*i<=prod:
        while prod%(i*i)==0:prod//=i*i;scale*=i
        i+=1
    k=r*(s*c-r*cc)
    return m,c,r,scale,prod,k

def fundamental(d):
    x0=isqrt(d)
    assert x0*x0!=d
    m,den=0,1
    oldp,p,oldq,q=1,x0,0,1
    a=x0
    while p*p-d*q*q!=1:
        m=den*a-m;den=(d-m*m)//den;a=(x0+m)//den
        oldp,p=p,a*p+oldp;oldq,q=q,a*q+oldq
    return p,q

def enumerate_pair(p,q,limit):
    m,c,r,scale,d,k=parameters(p,q)
    if k==0: raise ValueError('proportional affine forms require separate treatment')
    values=set()
    def record(y,z):
        if y%scale or z%r:return
        t=y//scale
        n,rem=divmod(t*t-c,m)
        if rem or not 18<=n<limit:return
        for mm,cc,_ in (p,q):
            if mm*n+cc<0 or isqrt(mm*n+cc)**2!=mm*n+cc:
                raise ValueError('square identity failed')
        values.add(n)
    if d==1:
        for f in range(1,isqrt(k)+1):
            g,rem=divmod(k,f)
            if rem or (f+g)%2:continue
            record((g+f)//2,(g-f)//2)
        return values
    a,b=fundamental(d)
    bound=isqrt((a*a*k-1)//d)
    if bound<2000:
        candidates=range(1,bound+1)
    else:
        M=5040
        squares={i*i%M for i in range(M)}
        possible=[y for y in range(1,M+1) if (d*y*y-k)%M in squares]
        candidates=(y for h in possible for y in range(h,bound+1,M))
    for y0 in candidates:
        square=d*y0*y0-k
        if square<0:continue
        z=isqrt(square);y=y0
        if z*z!=square or a*z>=d*b*y:continue
        while y*y<scale*scale*(m*limit+c):
            record(y,z)
            z,y=a*z+d*b*y,b*z+a*y
    return values
