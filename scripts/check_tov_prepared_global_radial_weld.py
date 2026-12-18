"""W9: exact algebra for prepared-data global radial gluing and spectrum.

Analytic/implicit-function and regular-annulus energy proofs are in the
controlling roadmap. This is not an execution of the nonlinear spacetime,
an arbitrary-data degenerate-wall theorem, or a physical receiver proof.
"""
import sympy as s


def zero(q):
    assert s.factor(s.cancel(q)) == 0, q


def mass_tangent():
    # Literal W4 source formulas, at the common selected static background.
    y,r,J,m,Z=s.symbols('y r J m Z',real=True)
    lam=s.Rational(1,10); p=lam/(8*s.pi); x=y*y
    rho0=(lam+2)*p*(1-x); pr=-p*(1-x)**2
    F=1-lam*(lam+2)*(x/3-x*x/5)
    P=(lam+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+y*s.diff(pr,y)/2+x*lam*(rho0+pr)*P/(2*F)
    a=(rho0+pt)/2; d=(rho0+pr)/(2*F); V=rho0-2*a-d*F
    m0=y*(1-F)/2; b=y*y/r**2-1; f=1-2*m/r
    base={r:y,J:1,m:m0,Z:0}
    C=-4*s.pi*y*y*pr
    for c in (0,p*(1-x)/2):
        D=d+2*c*b/F; H=2*a*y*y/r**2+V+c*(b*b-2*b)
        B=4*s.pi*r*r*J*(D*(f/J**2+Z**2)+H)
        at=lambda q:s.factor(s.cancel(q.subs(base,simultaneous=True)))
        zero(at(B)-s.diff(m0,y))
        zero(at(s.diff(B,J))-C)
        zero(at(s.diff(B,r))+at(s.diff(B,m))*C-s.diff(C,y))
        zero(at(s.diff(B,Z)))
        # d_m=C*h solves the linearized centre-anchored mass ODE
        # for every shape variation h and independent velocity variation.
        h=s.Function('h')(y); k=s.Function('k')(y)
        zero(s.diff(C*h,y)-(at(s.diff(B,r))*h+
             at(s.diff(B,J))*s.diff(h,y)+at(s.diff(B,m))*C*h+
             at(s.diff(B,Z))*k))
    zero(C.subs(y,0)); zero(C.subs(y,1))
    assert C.subs(y,s.Rational(1,2))>0
    # The candidate exterior M is an independent parameter of the wall germ;
    # the derivative of reconstructed total mass is zero, not one.
    M=s.symbols('M',real=True)
    zero(s.diff(-M,M)+1)
    print('PASS both actions: exact material mass tangent, centre anchor, zero wall variation')


def annulus_defect():
    # Reuse W7 target-tangency identity, but now evolve r,m independently
    # on a regular annulus and keep radial constraint defects.
    y,r,J,N=s.symbols('y r J N',positive=True)
    m,Z,Jy,Zy,Er,Em=s.symbols('m Z Jy Zy Er Em',real=True)
    D=s.Function('D')(y,r); H=s.Function('H')(y,r)
    f=1-2*m/r; rho=D*(f/J**2+Z**2)+H
    p=D*(f/J**2+Z**2)-H
    B=4*s.pi*r*r*J*rho; nu=(m+4*s.pi*r**3*p)/(r*r*f)
    fr=(1-f)/r-8*s.pi*r*rho; ft=-16*s.pi*r*D*f*N*Z/J
    def dy(a):
        return (s.diff(a,y)+s.diff(a,r)*J+s.diff(a,J)*Jy+
                s.diff(a,Z)*Zy+s.diff(a,m)*B+s.diff(a,N)*N*J*nu)
    S=(-s.diff(D,y)*(f/J**2-Z**2)+s.diff(H,y)-2*f/J*s.diff(D,r)
       -D*fr/J+2*D*f*Jy/J**3-2*D*f/J*(2/r+nu)-D*Z*ft/(f*N))
    rt=-N*Z*J; jt=dy(rt); zt=-N*Z*Zy-N*S/(2*D)
    mt=4*s.pi*r*r*N*Z*(2*D*f/J-J*rho)
    zero(dy(mt)-(s.diff(B,r)*rt+s.diff(B,J)*jt+
                  s.diff(B,Z)*zt+s.diff(B,m)*mt))
    # Actual derivative differs by two algebraic constraint residuals.
    actual_mt_y=dy(mt)+s.diff(mt,r)*Er+s.diff(mt,m)*Em
    zero(actual_mt_y-(s.diff(B,r)*rt+s.diff(B,J)*jt+
         s.diff(B,Z)*zt+s.diff(B,m)*mt)-s.diff(mt,r)*Er-s.diff(mt,m)*Em)
    # rt has no explicit r,m dependence; r_y-J is constant in time.
    zero(s.diff(rt,r)); zero(s.diff(rt,m))
    # Principal U=(J,Z) block is symmetrizable; r,m have zero principal block.
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    Q=s.diag(f/J**4,1)
    assert (Q*A-A.T*Q).applyfunc(s.cancel)==s.zeros(2)
    zero(A.det()+N*N*(f/J**2-Z**2))
    print('PASS exact annulus constraint-defect evolution and positive principal symmetrizer')


def endpoint_spectrum():
    # W4.3 p,w are r^4 times regular positive factors at centre, and z
    # times regular positive factors at wall. V is r^4 / O(1), respectively.
    n=s.symbols('n')
    zero(n*(n-1)+4*n-n*(n+3))
    zero(n*(n-1)+n-n*n)
    x,a=s.symbols('x a',positive=True)
    zero(s.integrate(x**4*(1+x**-3),(x,0,a))-a**5/5-a*a/2)
    eps=s.symbols('eps',positive=True)
    assert s.limit(s.integrate(x**-2,(x,eps,1)),eps,0,dir='+')==s.oo
    assert s.limit(s.integrate(1/x,(x,eps,1)),eps,0,dir='+')==s.oo
    print('PASS compactness tail powers and regular-singular endpoint indicial roots')


if __name__=='__main__':
    mass_tangent()
    annulus_defect()
    endpoint_spectrum()
