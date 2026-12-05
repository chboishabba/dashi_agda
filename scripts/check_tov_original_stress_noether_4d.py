"""W3.5 original TOV radial sigma-model tensor Noether identity.
Both 4D covariant components ∇_mu T^mu_nu = -Y_nu*Euler are derived
from original a,d,V; no independently assumed conserved matter current.
This algebra does not prove time continuation or boundary flux regularity.
"""
import sympy as s

def zero(z):
    assert s.factor(s.cancel(z))==0,s.factor(z)

def main():
    r=s.symbols('r',positive=True)
    Y,U,Yr,Ur,Yrr,Acc,F,Fr,Ft,N,Q,nu=s.symbols(
        'Y U Yr Ur Yrr Acc F Fr Ft N Q nu',real=True)
    d,a,V=[s.Function(n)(Y*Y) for n in ('d','a','V')]
    rho=d*(F*Yr**2+U**2/N**2)+2*a*Y**2/r**2+V
    pr=d*(F*Yr**2+U**2/N**2)-2*a*Y**2/r**2-V
    pt=-d*(F*Yr**2-U**2/N**2)-V
    C=-2*d*U*Yr/N**2
    def dt(z):return sum(s.diff(z,x)*val for x,val in (
        (Y,U),(U,Acc),(Yr,Ur),(F,Ft),(N,N*Q)))
    def dr(z):return s.diff(z,r)+sum(s.diff(z,x)*val for x,val in (
        (Y,Yr),(U,Ur),(Yr,Yrr),(F,Fr),(N,N*nu)))
    E=(2*d*Acc/N**2+s.diff(d,Y)*(-F*Yr**2+U**2/N**2)
       +2*Y**2*s.diff(a,Y)/r**2+4*a*Y/r**2+s.diff(V,Y)
       -d*Fr*Yr-2*d*F*Yrr-2*d*F*Yr*(2/r+nu)
       -2*d*U*Q/N**2-d*U*Ft/(F*N**2))
    divr=(dt(C)+dr(pr)+(Q-Ft/(2*F))*C
          +(nu+2/r)*pr+nu*rho-2*pt/r)
    divt=(-dt(rho)-N*N*F*dr(C)-Ft/(2*F)*(-rho-pr)
          -(3*N*N*nu*F+N*N*Fr/2+2*N*N*F/r)*C)
    zero(divr+Yr*E)
    zero(divt+U*E)
    assert s.diff(divr,Acc)==-2*d*Yr/N**2
    assert s.diff(divt,Acc)==-2*d*U/N**2
    # Withhold the full tangential contribution from radial divergence.
    assert s.factor(divr+2*pt/r+Yr*E)!=0
    # Withhold both momentum-source terms from temporal divergence.
    assert s.factor(divt+N*N*F*dr(C)+
        (3*N*N*nu*F+N*N*Fr/2+2*N*N*F/r)*C+U*E)!=0
    zero(divr.subs(Acc,s.solve(s.Eq(E,0),Acc)[0]))
    zero(divt.subs(Acc,s.solve(s.Eq(E,0),Acc)[0]))
    print('PASS original a,d,V full radial/time 4D stress Noether identity')
    print('PASS tangential traction and momentum-source omission controls')
    print('OPEN original field PDE continuation and moving boundary regularity')

if __name__=='__main__':main()
