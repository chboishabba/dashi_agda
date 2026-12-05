"""Exact rational controls for truncated-power smoothstep and its jets."""
from fractions import Fraction as F
from math import isqrt
import sympy as sp


def rp(t, m):
    return max(t, 0)**m


def jet(t, d):
    from math import prod
    return sum(c*prod(range(m-d+1,m+1))*rp(t-a,m-d)
               for a,m,c in [(0,3,10),(0,4,-15),(0,5,6),
                             (1,3,-10),(1,4,-15),(1,5,-6)])


def main():
    t=sp.symbols('t')
    p=10*t**3-15*t**4+6*t**5
    assert sp.expand(p-10*(t-1)**3-15*(t-1)**4-6*(t-1)**5)==1
    jets=0
    for i in range(-256,513):
        v=F(i,256)
        expected=(v**3*(10-15*v+6*v*v),30*v*v*(1-v)**2,60*v*(1-v)*(1-2*v)) if 0<=v<=1 else (F(v>1),0,0)
        for d in range(3):
            assert jet(v,d)==expected[d]
            jets+=1
    weights=0
    for x in range(2,257):
        h=isqrt(x-1)+1
        for n in range(x+h+2):
            w=jet(F(n-1),0)*jet(F(x+h-n,h),0)
            if n>=2:
                expected=1 if n<=x else 0 if n>=x+h else jet(F(x+h-n,h),0)
                assert w==expected
            else:
                assert w==0
            weights+=1
    print(f'PASS jet={jets} weights={weights}')


if __name__=='__main__':
    main()
