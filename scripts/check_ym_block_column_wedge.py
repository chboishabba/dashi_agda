"""Exact block-column comparison constants and finite kernel controls.
Not a continuous Wilson equilibrium simulation or an isotropic gap proof.
"""
from fractions import Fraction as F
from random import Random
from itertools import product
import sympy as S


def run():
    n = 0
    def ck(x):
        nonlocal n
        assert bool(x), n
        n += 1

    z = S.symbols('z')
    tail = (1+z)/(1-z)**3-1
    ck(S.simplify(tail-(z*(4-3*z+z*z)/(1-z)**3))==0)
    ck(tail.subs(z,S.Rational(1,20))<S.Rational(1,4))
    ck(sum(F(3)**k/F(S.factorial(k)) for k in range(9))>20)
    # e^(1/32) <= 32/31 by its positive geometric majorant.
    ck(F(5,3)*F(32,31)<3)
    ck(F(108,256)<F(1,2))
    for m in range(1,129):
        # e^gamma = (4/3)^(1/m). Use a rational block majorant.
        for d in range(1,4*m+1):
            k=d//m
            weighted=F(1,2)**k*F(4,3)**(k+1)
            ck(weighted<=F(4,3))
        ck(12*F(1,256*m)*(1+8*m)<=F(108,256))
        for N in [2*m+1,3*m+1,5*m+3]:
            row=sum(F(1,2)**(d//m)*F(4,3)**(d//m+1) for d in range(1,N))
            ck(1+2*row<=1+8*m)
    # Finite positive block kernels: arbitrary future messages do not worsen
    # a ratio bound of [lo,hi]. Exact normalized transition comparison.
    rng=Random(408)
    for _ in range(512):
        base=[[F(rng.randint(75,125),100) for j in range(4)] for i in range(4)]
        future=[F(rng.randint(1,100),rng.randint(1,9)) for j in range(4)]
        rows=[]
        for row in base:
            a=[x*y for x,y in zip(row,future)]; Z=sum(a)
            rows.append([x/Z for x in a])
        for i,j in product(range(4),repeat=2):
            tv=sum(abs(x-y) for x,y in zip(rows[i],rows[j]))/2
            ck(tv<=F(1,4))
            ck(tv<=F(1,2))
    # Explicit weighted comparison and pin forcing budget.
    q=F(108,256)
    ck((4+q)/(1-q)<9)
    print(f'PASS: {n} exact rational/symbolic assertions')


if __name__=='__main__':
    run()
