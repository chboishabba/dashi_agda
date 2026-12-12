from fractions import Fraction as Q
from itertools import product
from random import Random
from math import prod
import hashlib

rng=Random(369)
checks=0

def xorconv(a,b):
    c={}
    for x,v in a.items():
        for y,w in b.items():
            c[x^y]=c.get(x^y,Q(0))+v*w
    return c

def coeff(rows):
    z={0:Q(1)}
    for mask,a in rows:
        z=xorconv(z,{0:Q(1),mask:a})
    return z

def chi(x,u):
    return (-1)**((x&u).bit_count()%2)

def direct(rows,n):
    w=[prod(1+a*chi(x,u) for u,a in rows) for x in range(1<<n)]
    return {u:sum(w[x]*chi(x,u) for x in range(1<<n))/len(w) for u in range(1<<n)}

for rank in range(4):
    # Two row spans with shared first rank bits and two private bits each.
    wspan=list(range(1<<rank))
    A=[w | (p<<rank) for w in wspan for p in range(4)]
    B=[w | (p<<(rank+2)) for w in wspan for p in range(4)]
    for _ in range(12):
        ra=[(u,Q(rng.randrange(-7,8),8)) for u in A if u]
        rb=[(u,Q(rng.randrange(-7,8),8)) for u in B if u]
        za,zb=coeff(ra),coeff(rb)
        full=direct(ra+rb,rank+4)
        z0=sum(za[w]*zb[w] for w in wspan)
        assert z0==full[0]>0; checks+=1
        for u in A:
            for v in B:
                z=sum(za[u^w]*zb[v^w] for w in wspan)
                assert z==full[u^v]; checks+=1
        if rank==1:
            alpha,beta=za[1]/za[0],zb[1]/zb[0]
            for u,v in product(A,B):
                fa,fb=za[u]/za[0],zb[v]/zb[0]
                ga,gb=za[u^1]/za[0],zb[v^1]/zb[0]
                cov=full[u^v]/z0-full[u]/z0*full[v]/z0
                assert cov==(ga-alpha*fa)*(gb-beta*fb)/(1+alpha*beta)**2
                checks+=1
# Positive 2x2 block weights with rational square-root cross-ratio.
# All matrices have positive square entries, so coefficient exact.
def tau(k):
    a,b,c,d=k
    # used only on square-entry matrices
    from math import isqrt
    def sqrtq(x):
        n,d=isqrt(x.numerator),isqrt(x.denominator)
        assert n*n==x.numerator and d*d==x.denominator
        return Q(n,d)
    x,y=sqrtq(a*d),sqrtq(b*c)
    return abs(x-y)/(x+y)

def mm(k,l):
    a,b,c,d=k; e,f,g,h=l
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)

def rowdiff(k,h):
    a,b,c,d=k; x,y=h
    return abs(a*x/(a*x+b*y)-c*x/(c*x+d*y))
for _ in range(400):
    ks=[tuple(Q(rng.randrange(1,8)**2) for i in range(4)) for j in range(4)]
    k=ks[0]
    for l in ks[1:]: k=mm(k,l)
    bound=prod(tau(z) for z in ks)
    for h in [(Q(1),Q(1)),(Q(1),Q(9)),(Q(8),Q(1))]:
        assert rowdiff(k,h)<=bound; checks+=1
    # Exact two-arc periodic endpoint law. Covariance of +/-1 endpoints
    # bounded by sum of arc contraction constants.
    A=mm(ks[0],ks[1]); B=mm(ks[2],ks[3])
    M=tuple(A[i]*B[j] for i,j in enumerate((0,2,1,3)))
    assert 4*abs(M[0]*M[3]-M[1]*M[2])/sum(M)**2 <= tau(ks[0])*tau(ks[1])+tau(ks[2])*tau(ks[3]); checks+=1
print(f'{checks} exact overlap, normalized covariance and physical-chain arithmetic checks PASS')
print('blob',hashlib.sha1(f'blob {len(open(__file__,"rb").read())}\0'.encode()+open(__file__,"rb").read()).hexdigest())
