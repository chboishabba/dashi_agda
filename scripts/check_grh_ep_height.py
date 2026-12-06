"""Exact finite Abel, parity-tail and character-sign regressions.
These are arithmetic checks, not Lean or analytic theorem acceptance.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd


def main():
    a=F(5,7)
    heights=[-2,-1,-a,-F(1,3),F(0),F(1,3),a,1,2]
    cases=0
    for U in (a,F(1),F(2)):
        for mult in product(range(3),repeat=len(heights)):
            atoms=[(abs(t),m) for t,m in zip(heights,mult) if abs(t)<=U and m]
            def N(t): return sum(m for y,m in atoms if y<=t)
            grid=sorted({a,U}|{y for y,m in atoms if a<y<U})
            integral=sum((N(l)*(F(1)/l-F(1)/r) for l,r in zip(grid,grid[1:])),F(0))
            lhs=sum((2*m if y<=a else F(m)/y for y,m in atoms),F(0))
            assert lhs==F(3,5)*N(a)+F(N(U))/U+integral
            clipped=sum((F(m)/max(a,y) for y,m in atoms),F(0))
            assert clipped==F(N(U))/U+integral
            cases+=1
    tails=0
    for x in range(2,129):
        for n in range(1,33):
            odd=sum((F(1,x**(2*j+1)*(2*j+1)) for j in range(n)),F(0))
            even=sum((F(1,x**(2*j+2)*(2*j+2)) for j in range(n)),F(0))
            oddrem=F(1,x**(2*n+1)*(2*n+1))/(1-F(1,x*x))
            evenrem=F(1,x**(2*n+2)*(2*n+2))/(1-F(1,x*x))
            assert odd+oddrem<=1 and even+evenrem<=F(1,6)
            tails+=1
    # For a finite cyclic dual, multiplication by the order-two
    # evaluation sign has exactly half odd characters. Include tensors.
    parity=0
    for m,n in product(range(1,17),repeat=2):
        for a0,b0 in product(range(m),range(n)):
            if (a0,b0)==(0,0) or 2*a0%m or 2*b0%n:
                continue
            signs=[(F(a0*i,m)+F(b0*j,n))%1 for i,j in product(range(m),range(n))]
            assert set(signs)=={F(0),F(1,2)}
            assert 2*signs.count(F(1,2))==m*n
            parity+=1
    print(f'PASS boundary={cases} tail={tails} parity={parity}')


if __name__=='__main__': main()
