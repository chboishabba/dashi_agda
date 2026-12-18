#!/usr/bin/env python3
"""Exact comparators for conditional interface chord and ratio estimates."""
from fractions import Fraction as Q
from itertools import product


def mul(a, b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)


def inv(a):
    return (a[0],-a[1],-a[2],-a[3])


def norm2(a):
    return sum(v*v for v in a)


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def run():
    checks=0
    one=(1,0,0,0)
    group=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (1,-1)]
    group += [(Q(3,5),Q(4,5),0,0),(Q(5,13),0,Q(12,13),0),(Q(7,25),0,0,Q(24,25))]
    for L,P in product(group,repeat=2):
        # Re tr(LP-P)=Re tr((L-I)(P-I))+Re tr(L-I), normalized trace.
        a2=norm2(sub(L,one)); p2=norm2(sub(P,one)); diff=mul(L,P)[0]-P[0]
        assert diff+a2/Q(2)==mul(sub(L,one),sub(P,one))[0]; checks+=1
        assert (diff+a2/Q(2))**2<=a2*p2; checks+=1
        assert norm2(sub(P,one))==2*(1-P[0]); checks+=1
        for R in group:
            # Simultaneous left/right perturbations of the actual product.
            direct=mul(mul(L,P),R)[0]-mul(L,P)[0]-mul(P,R)[0]+P[0]
            assert direct==mul(mul(sub(L,one),P),sub(R,one))[0]; checks+=1
            assert direct**2<=a2*norm2(sub(R,one)); checks+=1
    # Arbitrary correlated two-point conditional gauge law, rational likelihoods.
    for a,b,c,d in product((Q(1,2),Q(1),Q(2)),repeat=4):
        for w in (Q(1,5),Q(1,2),Q(4,5)):
            E=lambda v:w*v[0]+(1-w)*v[1]
            R=(a,b); S=(c,d); m=E(R); n=E(S)
            r=tuple(v/m for v in R); s=tuple(v/n for v in S)
            x=E(tuple(u*v for u,v in zip(r,s)))
            assert x-1==E(tuple((u-1)*(v-1) for u,v in zip(r,s))); checks+=1
            assert 1/m<=E(tuple(1/v for v in R)); checks+=1
            assert 1/x<=m*n*E(tuple(1/(u*v) for u,v in zip(R,S))); checks+=1
            assert (x-1)**2<=E(tuple((u-1)**2 for u in r))*E(tuple((v-1)**2 for v in s)); checks+=1
            for t in (Q(1,2),Q(2)):
                y=E((r[0]*s[0]*t,r[1]*s[1]/t))
                assert min(t,1/t)*x<=y<=max(t,1/t)*x; checks+=1
    # Deterministic weighted budgets: Cauchy-Schwarz and Young's inequality
    # in the exact rational square-root-energy variables.
    for v in product(range(4),repeat=3):
        for a in ((Q(1,4),Q(1,4),Q(1,2)),(Q(0),Q(1,3),Q(2,3))):
            A=sum(a); Y=sum(x*y for x,y in zip(a,v)); Z=sum(x*y*y for x,y in zip(a,v))
            assert Y*Y<=A*Z; checks+=1
            for lam in (Q(1,2),Q(1),Q(2)):
                theta=Q(1,3)
                assert lam*Y<=theta*Z/A+lam*lam*A*A/(4*theta); checks+=1
    print(f'{checks} exact assertions PASS')


if __name__=='__main__':
    run()
