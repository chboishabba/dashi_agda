"""W3.4 independent 4D contracted Bianchi angular receiver.

For a spherically symmetric symmetric Einstein residual E^mu_nu, the radial
Bianchi identity determines E^theta_theta in terms of radial residuals
AND the time derivative of the momentum residual. Initial constraints
alone are not enough. This is an exact geometry identity, not PDE existence.
"""
import sympy as s
from functools import lru_cache


def main():
    t,r,th,ph=s.symbols('t r theta phi',real=True)
    N=s.Function('N')(t,r);f=s.Function('f')(t,r)
    g=s.diag(-N*N,1/f,r*r,r*r*s.sin(th)**2)
    gi=g.inv();xs=(t,r,th,ph)
    @lru_cache(None)
    def G(u,i,j):
        return s.factor(sum(gi[u,k]*(s.diff(g[k,j],xs[i])+
            s.diff(g[k,i],xs[j])-s.diff(g[i,j],xs[k]))/2
            for k in range(4)))
    A=s.Function('A')(t,r);B=s.Function('B')(t,r)
    C=s.Function('C')(t,r);S=s.Function('S')(t,r)
    E=s.zeros(4)
    E[0,0]=A;E[1,1]=B;E[0,1]=C;E[1,0]=-N*N*f*C
    E[2,2]=S;E[3,3]=S
    # Explicitly compute 4D covariant divergence in the radial direction.
    div=sum(s.diff(E[i,1],xs[i])+sum(
        G(i,i,k)*E[k,1]-G(k,i,1)*E[i,k] for k in range(4))
        for i in range(4))
    expected=(s.diff(C,t)+s.diff(B,r)
      +(s.diff(N,t)/N-s.diff(f,t)/(2*f))*C
      +(s.diff(N,r)/N+2/r)*B
      -s.diff(N,r)/N*A-2*S/r)
    assert s.simplify(div-expected)==0
    # Full vanishing radial+momentum residual as spacetime functions pays
    # S=0. On a single slice Ct may be nonzero and must be carried.
    assert s.simplify(expected.subs({
        A:0,B:0,C:0,s.diff(B,r):0,s.diff(C,t):0})+2*S/r)==0
    Ct=s.Symbol('Ct',real=True)
    initial=(expected.subs(s.diff(C,t),Ct).subs({
        A:0,B:0,C:0,s.diff(B,r):0}))
    assert s.simplify(initial-(Ct-2*S/r))==0
    assert s.simplify(initial.subs({Ct:1,S:0}))!=0
    print('PASS independent full-4D Bianchi angular/radial residual identity')
    print('PASS initial-slice missing momentum propagation negative control')
    print('OPEN Einstein-material time continuation and degenerate moving boundary')


if __name__=='__main__':
    main()
