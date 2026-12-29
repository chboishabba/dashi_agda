"""W8 exact endpoint normal-form checks for both original radial actions.
Analytic majorant argument is written in the roadmap; these are its algebra
and finite coefficient regressions, NOT a global centre-wall matching proof.
"""
import sympy as s
from fractions import Fraction as F


def zero(a):
    if isinstance(a,s.MatrixBase):
        assert a.applyfunc(lambda v:s.factor(s.cancel(v)))==s.zeros(*a.shape),a
    else:assert s.factor(s.cancel(a))==0,a


def main():
    y,q,J,N,d,c,V=s.symbols('y q J N d c V',positive=True)
    Z,mu=s.symbols('Z mu',real=True)
    # Original central a=d, F0=1, repaired c or bare c=0.
    D=d+2*c*(q**-2-1)
    H=2*d/q**2+V+c*(q**-4-4*q**-2+3)
    B=q*s.diff(D,q)*(1/J**2-Z**2)-q*s.diff(H,q)-2*s.diff(D,q)/J-4*D/(J*q)
    A=N*s.Matrix([[Z,J],[1/J**3,Z]])
    C=-A.inv()*s.Matrix([0,N*B/(2*D)])
    rho=D*(1/J**2+Z**2)+H
    M=4*s.pi*q*q*J*rho-3*mu
    mu0=4*s.pi*q**3*rho.subs({J:q,Z:0})/3
    state=s.Matrix([q,J,Z,mu,N]);base={J:q,Z:0,mu:mu0}
    residue=s.Matrix([J-q,C[0],C[1],M,0])
    zero(residue.subs(base,simultaneous=True))
    K=residue.jacobian(state).subs(base,simultaneous=True).applyfunc(s.factor)
    zero(K[:3,:3]-s.Matrix([[-1,1,0],[2,-2,0],[0,0,0]]))
    n=s.symbols('n',positive=True)
    zero((n*s.eye(5)-K).det()-n**3*(n+3)**2)
    zero(K[3,3]+3);zero(K[:3,3:]);zero(K[4,:])
    # Off-shell central isotropy cannot be dropped.
    a=s.symbols('a',positive=True)
    zero((B-q*s.diff(2*(a-d)/q**2,q)).subs({J:q,Z:0})-4*(a-d)/q**2)
    # Verify actual source centre constants and positive coefficients.
    l=s.Rational(1,10);x=s.symbols('x');p=l/(8*s.pi)
    rho0=(l+2)*p*(1-x);pr=-p*(1-x)**2
    f0=1-l*(l+2)*(x/3-x*x/5)
    pot=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+x*s.diff(pr,x)+x*l*(rho0+pr)*pot/(2*f0)
    dc=((rho0+pr)/(2*f0)).subs(x,0);ac=((rho0+pt)/2).subs(x,0)
    zero(ac-dc);assert dc>0
    for cc in (0,p/2):assert D.subs({d:dc,c:cc,q:1})>0
    # Wall: W2=0, W1=-R_t/Nw, inverse chart and radial mass defect anchor.
    R,Nw,f,L=s.symbols('R Nw f L',positive=True);v=s.symbols('v',real=True)
    J2=(f-v*v/Nw**2)/L; W1=-v/Nw
    zero((f-W1**2)/J2-L);zero(-Nw*W1-v)
    P=s.diag(0,1,0,0,0)
    zero((n*s.eye(5)+P).det()-n**4*(n+1))
    # Positive recurrence denominators: finite coefficientwise majorant
    # comparator for the fixed diagonal singular projector. Both signs of
    # a derivative coefficient are represented by the positive scalar sum.
    # v_z+P v/z=B v_t+F, v(t,0)=0, use t-polynomial series exactly.
    t,z=s.symbols('t z');degree=7
    b=s.Matrix([[1,-2],[2,1]])
    actual=[s.zeros(2,1)];upper=[s.S.Zero]
    for k in range(1,degree+1):
        force=s.Matrix([1+t,-1+2*t]) if k==1 else s.zeros(2,1)
        force_upper=2+2*t if k==1 else 0
        acoef=(k*s.eye(2)+s.diag(0,1)).inv()*(b*actual[-1].diff(t)+force+actual[-1])
        ucoef=s.expand((3*s.diff(upper[-1],t)+force_upper+upper[-1])/k)
        for component in acoef:
            for i in range(degree+1):
                assert abs(s.expand(component).coeff(t,i))<=ucoef.coeff(t,i)
        actual.append(acoef);upper.append(ucoef)
    # Nonlinear residue majorant uses U^2/y <= U*U_y coefficientwise
    # when U has nonnegative coefficients and no constant normal term.
    U=sum(F(k, k+1)*z**k for k in range(1,degree+1))
    diff=s.Poly(s.expand(U*s.diff(U,z)-U**2/z),z)
    assert all(v>=0 for v in diff.all_coeffs())
    print('PASS actual central residue spectrum 0,0,0,-3,-3 and positive normal inverses')
    print('PASS original central isotropy and both repaired/bare positive coefficients')
    print('PASS actual wall chart and fixed diagonal normal inverse, signed speed retained')
    print('PASS finite coefficientwise majorant regressions; analytic proof in roadmap')
    print('OPEN matching centre and wall analytic germs on common Cauchy data')


if __name__=='__main__':main()
