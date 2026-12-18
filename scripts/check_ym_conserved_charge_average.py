#!/usr/bin/env python3
"""Exact tensor/orbit and charge overlap comparators; not Wilson integration."""
from fractions import Fraction as Q
import sympy as S


def run():
    checks = 0
    r, u, s = S.symbols('r u s', positive=True)
    # Timelike rest-frame spatial covariance a*delta_ij delta_kl + b*traceless projector.
    for k in range(1, 9):
        p = S.Matrix([k, 2*k+1, 3-k]); p2 = p.dot(p)
        for a in (0, 1, 3):
            for b in (0, 2, 5):
                v = sum(p[i]*p[j]*p[l]*p[m]*(a*(i==j)*(l==m) + b*(Q(int(i==l and j==m)+int(i==m and j==l),2)-Q(int(i==j and l==m),3))) for i in range(3) for j in range(3) for l in range(3) for m in range(3))
                assert v == (a+Q(2,3)*b)*p2**2; checks+=1
    # Null rotations on the transverse span (p,e1,e2) fix only p tensor p.
    a,b,c,d,e,f=S.symbols('a b c d e f'); M=S.Matrix([[a,b,c],[b,d,e],[c,e,f]])
    N1=S.Matrix([[1,1,0],[0,1,0],[0,0,1]]); N2=S.Matrix([[1,0,1],[0,1,0],[0,0,1]])
    sol=S.solve(list(N1*M*N1.T-M)+list(N2*M*N2.T-M),(b,c,d,e,f))
    assert sol=={b:0,c:0,d:0,e:0,f:0}; checks+=1
    # Orbit weight including a light-cone atom, and gapless massive continuum ds on [0,1].
    assert S.integrate(2*S.pi*r**5,(r,0,u))==S.pi*u**6/3; checks+=1
    assert S.simplify(S.integrate(4*S.pi*r**6*(u-r),(r,0,u))-S.pi*u**8/14)==0; checks+=1
    # Exact dyadic overlap control for the critical E^5 model and average bound.
    for L in range(1,33):
        sums=Q(0)
        for i in range(L):
            for j in range(L):
                R,S0=2**i,2**j
                ov=Q(R**3*S0**3,(R+S0)**6)
                bound=Q(1,2**(3*abs(i-j)))
                assert ov<=bound; checks+=1
                sums+=ov
        assert sums/L**2<=Q(9,7*L); checks+=1
    print(f'{checks} exact assertions PASS')

if __name__=='__main__':run()
