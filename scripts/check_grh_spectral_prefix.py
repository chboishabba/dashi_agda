"""Exact finite dyadic prefix and public observer checks, not kernel acceptance."""
from fractions import Fraction as F
from itertools import product
import sympy as sp

def main():
    prefixes=0
    for b,c in product([F(0),F(1,3),F(2),F(17,5)], repeat=2):
        for j in range(16):
            s=F(0)
            for m in range(65):
                rhs=(2*b+2*(j+1)*c)/2**j
                remainder=(2*b+2*(j+m+1)*c)/2**(j+m)
                assert s==rhs-remainder and s<=rhs
                s+=(b+(j+m)*c)/2**(j+m)
                prefixes+=1
    # Coarse sums retain constant weights, but not varying weights.
    details=0
    for a,b,c,d in product(range(-2,3),repeat=4):
        s,t=a+b,c+d
        assert (s-b,b,t-d,d)==(a,b,c,d)
        assert 2*a+2*b-3*c-3*d==2*s-3*t
        details+=1
    assert (1+(-1))==0 and (1-(-1))!=0
    u=sp.symbols('u',positive=True)
    D=sp.symbols('D',real=True)
    assert sp.simplify(sp.diff(D*sp.log(u)+sp.log(u)**2/2,u)-(D+sp.log(u))/u)==0
    assert sp.simplify(sp.diff(-(D+sp.log(u)+1)/u,u)-(D+sp.log(u))/u**2)==0
    print(f'PASS dyadic_prefix={prefixes} coarse_detail={details} primitives=2')
if __name__=='__main__':
    main()
