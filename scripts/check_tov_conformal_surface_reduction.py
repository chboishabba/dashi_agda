"""W11.10 conformal constraint and frozen surface form regression.
Exact algebra and finite Ritz witnesses, not coupled evolution or kernel acceptance.
"""
import sympy as s


def zero(expr):
    assert s.cancel(s.expand(expr)) == 0, expr


def conformal():
    e=s.Symbol('e'); u, S, rho, curvature, lap=s.symbols('u S rho curvature lap')
    phi=1+e*u
    # Scalar curvature phi^-5(-8 Delta phi+R phi); original stress rho=S+V.
    V=rho-S
    source=-8*e*lap+curvature*phi-16*s.pi*(phi*S+phi**5*V)
    zero(source.diff(e).subs(e,0).subs(curvature,16*s.pi*rho)-8*(-lap+8*s.pi*(S-rho)*u))
    # Repair has zero first jet on B=B0. Potential of lapse =4pi(rho+sum p).
    R,T,U=s.symbols('R T U'); S0=R+T+U
    zero(4*s.pi*(rho+sum(2*x-rho for x in (R,T,U)))-8*s.pi*(S0-rho))
    # Exact conformal gravitational density second jet with fixed lapse.
    density=curvature*phi**2-8*phi*e*lap
    zero(density.diff(e,2).subs(e,0)-2*curvature*u*u+16*u*lap)
    r=s.symbols('r',positive=True)
    A,N,v,w=[s.Function(n)(r) for n in ('A','N','v','w')]
    q=s.diff(A*s.diff(N,r),r)/(w*N)
    zero(N*(-s.diff(A*s.diff(N*v,r),r)+w*q*N*v)+s.diff(A*N*N*s.diff(v,r),r))
    print('PASS original conformal Hamiltonian linearization, lapse potential, gravity second jet and ground-state transform')


def surface():
    R=s.Rational(21,10); T=s.Rational(13333,3240)
    z=s.symbols('z',positive=True)
    for C in (0,1):
        H=s.Matrix([[2*R-C,2*T-3*C],[2*T-3*C,2*T-C]])
        b=-H[0,1]/H[1,1]; v=s.Matrix([1,b])
        ray=s.factor((v.T*H*v)[0]/(R+T*b*b)); assert ray<0
        # Frozen variational form in exponential-polynomial basis.
        # Integrate monomials exactly, avoiding numerical eigensolver authority.
        basis=[s.laguerre(i,2*z) for i in range(4)]
        def integ(expr):
            p=s.Poly(s.expand(expr),z)
            return sum(c*s.factorial(j[0]+1)/2**(j[0]+2) for j,c in p.terms())
        def Q(a,b):
            ap=s.diff(a,z)-a; bp=s.diff(b,z)-b
            return R*ap**2+T*b*b+(R-C)*a*a+(T-C)*bp*bp+(-2*T+4*C)*ap*b+(-2*T+2*C)*a*bp
        a=s.Matrix(s.symbols('a:4')); bvec=s.Matrix(s.symbols('b:4')); p=s.Matrix(basis)
        af=a.dot(p); bf=bvec.dot(p); variables=list(a)+list(bvec)
        stiffness=s.hessian(integ(Q(af,bf)),variables)/2
        mass=s.hessian(integ(R*af**2+T*bf**2),variables)/2
        assert all(mass[:j,:j].det()>0 for j in range(1,9))
        trial=s.Matrix([1,0,0,0,b,0,0,0]); zero((trial.T*(stiffness-ray*mass)*trial)[0])
        # First regular flux compatibility can be satisfied within the basis.
        # a(0)=1,b(0)=b and a'(0),b'(0) fixed by residue.
        delta=s.symbols('delta',positive=True)
        aa=1+(1+(T-2*C)*b/R)*z
        bb=b+(b+1)*z  # corrected below: b'(0)=a(0) for beta=-2(T-C)
        zero(2*R*(s.diff(aa,z)-aa).subs(z,0)+(-2*T+4*C)*bb.subs(z,0))
        zero(2*(T-C)*(s.diff(bb,z)-bb).subs(z,0)+(-2*T+2*C)*aa.subs(z,0))
        # Corrections of slope d at z=0: d*z exp(-z/delta) have vanishing weighted derivative norm.
        zero(s.integrate(z*(1-z/delta)**2*s.exp(-2*z/delta),(z,0,s.oo))-delta**2/8)
        print('action',C,'negative Rayleigh upper bound',ray,'=',float(ray),'mass rank',mass.rank())
    print('PASS frozen two-polarization variational pencil, exact negative Rayleigh witnesses, residue slope and thin correction scaling')


if __name__=='__main__':
    conformal(); surface()
