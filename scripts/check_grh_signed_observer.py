"""Exact finite public signed-observer identities; no factoring or analytic test."""
from itertools import product
from math import gcd
from fractions import Fraction as F


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def total(xs):
    r=(0,0)
    for x in xs:
        r=add(r,x)
    return r


def check(q, units, chars):
    cases=0
    for mask in product((-1,0,1),repeat=len(units)):
        # Exact integer weights; include nonunit n in the original signal.
        for x in range(0,2*q+1):
            w=[(n*n+3*n+1)%11-5 for n in range(x+1)]
            obs=sum(c*sum(w[n] for n in range(x+1) if n%q==a)
                    for a,c in zip(units,mask))
            terms=[]
            for ch in chars:
                coeff=total(mul((c,0),ch[pow(a,-1,q)]) for a,c in zip(units,mask))
                moment=total(mul((w[n],0),ch.get(n%q,(0,0))) for n in range(x+1))
                terms.append(mul(coeff,moment))
            assert total(terms)==(len(units)*obs,0)
            cases+=1
    return cases


def main():
    u5=[1,2,4,3]
    powers=[(1,0),(0,1),(-1,0),(0,-1)]
    c5=[{a:powers[(i*j)%4] for j,a in enumerate(u5)} for i in range(4)]
    u8=[1,3,5,7]
    c8=[{a:(s**(j%2)*t**(j//2),0) for j,a in enumerate(u8)}
        for s,t in product((-1,1),repeat=2)]
    assert all(gcd(a,5)==1 for a in u5)
    assert all(gcd(a,8)==1 for a in u8)
    n=check(5,u5,c5)+check(8,u8,c8)
    # Exact continuous shell antiderivative constants via SymPy.
    import sympy as sp
    t=sp.symbols('t',positive=True)
    D=sp.symbols('D',real=True)
    assert sp.simplify(sp.diff(D*sp.log(t)+sp.log(t)**2/2,t)-(D+sp.log(t))/t)==0
    assert sp.simplify(sp.diff(-(D+sp.log(t)+1)/t,t)-(D+sp.log(t))/t**2)==0
    print(f'PASS signed_projection={n} shell_primitives=2')

if __name__=='__main__':
    main()
