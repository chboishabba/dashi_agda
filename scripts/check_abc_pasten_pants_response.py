"""Pasten arXiv:2106.16165; classical integer determinantal divisors.
DASHI integration: additive pants derivative kernel and exact response generator.
Finite verification, not a proof of ABC or Alpoge's unpublished definition.
"""
from math import gcd, prod, lcm
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
import sympy as s

@lru_cache(None)
def row(n):
    return {int(p): n*int(e)//int(p) for p,e in s.factorint(n).items()}

def egcd(a,b):
    x,y,g=map(int,s.gcdex(a,b))
    return x,y,g

def exact_response(a,b):
    c=a+b
    ps=sorted(row(a).keys()|row(b).keys()|row(c).keys())
    A,B,C=[[row(n).get(p,0) for p in ps] for n in (a,b,c)]
    u=[x+y-z for x,y,z in zip(A,B,C)]
    v=[a*y-b*x for x,y in zip(A,B)]
    # Apply unimodular column operations to reduce u to (g,0,...,0).
    U=u[:]; V=v[:]; cols=[[int(i==j) for i in range(len(ps))] for j in range(len(ps))]
    for j in range(1,len(ps)):
        x,y=U[0],U[j]
        if y==0: continue
        r,t,g=egcd(x,y); q,k=-y//g,x//g
        old0,oldj=cols[0],cols[j]
        cols[0]=[r*i+t*l for i,l in zip(old0,oldj)]
        cols[j]=[q*i+k*l for i,l in zip(old0,oldj)]
        V[0],V[j]=r*V[0]+t*V[j],q*V[0]+k*V[j]
        U[0],U[j]=g,0
    assert all(x==0 for x in U[1:])
    g=gcd(*u); m=gcd(*(u[i]*v[j]-u[j]*v[i] for i,j in combinations(range(len(ps)),2)))
    G=gcd(*V[1:]); assert G==m//g
    ga,gb,gc=map(lambda R:gcd(*R),(A,B,C))
    assert G==gcd(c*ga*gb,b*ga*gc,a*gb*gc)//gcd(ga,gb,gc)
    if not G: return None
    # Explicit Bezout combination of kernel basis gives a response exactly G.
    w=[0]*len(ps); h=0
    for val,col in zip(V[1:],cols[1:]):
        if val==0: continue
        r,t,h=egcd(h,val)
        w=[r*i+t*j for i,j in zip(w,col)]
    assert h==G and sum(x*y for x,y in zip(u,w))==0
    assert sum(x*y for x,y in zip(v,w))==G
    da,db,dc=[sum(x*y for x,y in zip(R,w)) for R in (A,B,C)]
    assert da+db==dc and a*db-b*da==a*dc-c*da==c*db-b*dc==G
    rad=prod(ps); base=a*b*c//rad; assert G%base==0
    # gcd correction bounded by lcm of exponents on each leg.
    L=prod(lcm(*(int(e) for e in s.factorint(n).values())) for n in (a,b,c))
    assert G//base<=L and F(G,a*b)>=F(c,rad)
    return G,G//base,tuple(w),tuple(ps)

def main():
    count=0; peak=0
    for c in range(3,181):
        for a in range(1,c):
            if gcd(a,c)!=1: continue
            r=exact_response(a,c-a); assert r is not None
            count+=1;peak=max(peak,r[1])
    print('SymPy',s.__version__,'ordered primitive triples',count,'max gcd correction',peak)
    for a,b in [(1,8),(1,108),(3,125),(5,27),(32,49)]:
        print(a,b,a+b,exact_response(a,b))
    # Local p-derivation: exact truncated denominator on primitive integer legs.
    checks=0
    for p in list(s.primerange(2,32)):
        for n in range(1,181):
            f=F(1-n**(p-1),p)
            assert f.denominator==(p if n%p==0 else 1)
            checks+=1
    print('local Fermat quotient denominator checks',checks)
if __name__=='__main__':main()
