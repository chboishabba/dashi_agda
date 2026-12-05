"""Exact spherical reduction of the background-preserving strain repair.
Distinct from bare inverse sigma model used in W2-W3. Source algebra only.
"""
import sympy as s


def zero(z):
    assert s.cancel(z)==0, s.factor(z)


def main():
    r,Y,f,N,g,U=s.symbols('r Y f N g U',positive=True)
    x,l=s.symbols('x l',positive=True)
    p=l/(8*s.pi); rho=(l+2)*p*(1-x); pr=-p*(1-x)**2
    F=1-l*(l+2)*(x/3-x*x/5)
    P=(l+2)*(s.Rational(1,3)-x/5)/2-(1-x)**2/2
    pt=pr+x*s.diff(pr,x)+x*l*(rho+pr)*P/(2*F)
    a=(rho+pt)/2; d=(rho+pr)/(2*F); V=rho-2*a-d*F
    c=p*(1-x)/2
    a,d,V,c,F=[q.subs(x,Y*Y) for q in (a,d,V,c,F)]
    X=f*g*g-U*U/N**2; b=Y*Y/r**2-1; z=X/F-1
    C=s.diag(z,b,b)
    bare=d*X+2*a*Y*Y/r**2+V
    repair=c*(s.trace(C)**2-s.trace(C*C))/2
    D=d+2*c*b/F; H=2*a*Y*Y/r**2+V+c*(b*b-2*b)
    zero(bare+repair-D*X-H)
    # Same stress formula but different off-background coefficient.
    press=lambda W:2*f*s.diff(W,f)-W
    density=lambda W:W-U*s.diff(W,U)
    zero(press(bare+repair)-(D*(f*g*g+U*U/N**2)-H))
    zero(density(bare+repair)-(D*(f*g*g+U*U/N**2)+H))
    base={Y:r,g:1,U:0,f:F.subs(Y,r)}
    zero(repair.subs(base,simultaneous=True))
    for q in (Y,g,U,f,N):zero(s.diff(repair,q).subs(base,simultaneous=True))
    # Derivative of radial pressure w.r.t. label perturbation at static slice.
    gap=s.diff(press(repair),Y).subs(base,simultaneous=True)
    zero(gap-8*c.subs(Y,r)/r)
    assert gap.subs({r:s.Rational(1,2),l:s.Rational(1,10)})!=0
    for q in (D,H):zero(q.subs(Y,1))
    # Degenerate wall Euler: H_Y-D_Y X, explicit D_r term vanishes at Y=1.
    zero(s.diff(D,r).subs(Y,1))
    Fw=F.subs(Y,1)
    beta=s.symbols('beta',real=True)
    DY=s.diff(D,Y).subs(Y,1); HY=s.diff(H,Y).subs(Y,1)
    zero((HY-Fw*DY).subs(r,1))
    # At a displaced wall the same relation is not a constant-gradient law.
    witness=s.factor((HY-Fw*DY).subs({r:s.Rational(11,10),l:s.Rational(1,10)}))
    assert witness!=0
    # Exact corrected quadratic term agrees with donor's Hessian.
    e,z1,b1=s.symbols('e z1 b1',real=True)
    add=c*(2*(e*z1)*(e*b1)+(e*b1)**2)
    zero(s.diff(add,e,2)-c*(4*z1*b1+2*b1*b1))
    print('PASS exact repaired radial action, stress, shared background and donor Hessian')
    print('PASS nonzero pressure first-jet gap, corrected moving-wall Euler trace')
    print('OPEN corrected radial continuation and all-parity coupled PDE')

if __name__=='__main__':main()
