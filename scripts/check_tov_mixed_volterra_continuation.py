"""W10.5: scaled centre, weighted Volterra estimates, and causal port algebra.
Analytic a priori and difference proof in roadmap; not an existence receipt.
"""
import sympy as s


def zero(x):
    if isinstance(x, s.MatrixBase):
        assert x.applyfunc(lambda v:s.factor(s.cancel(v))) == s.zeros(*x.shape), x
    else:
        assert s.factor(s.cancel(x)) == 0, x


def scaled_centre():
    y,N,f,J,q=s.symbols('y N f J q',positive=True)
    a,b,ay,by,Ny,b0,b1,b2,reg=s.symbols('a b ay by Ny b0 b1 b2 reg',real=True)
    Z=y*b; Q=y*a
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    E=y*y*(b0+a*a*b1+b*b*b2)
    R=s.Matrix([2*N*Z*Q/y-Ny*Z*J,-N*E/y-N*Z*Z/y+y*reg])
    G=s.Matrix([a+y*ay+3*Q/y,b+y*by-Z/y])
    G5=s.Matrix([ay+4*a/y,by])
    zero(G-y*G5)
    zero(R/y-s.Matrix([2*N*b*a-Ny*b*J,-N*(b0+a*a*b1+b*b*b2+b*b)+reg]))
    S=s.diag(f/J**4,1); K=S*A; P=s.diag(4,0)
    zero(K-K.T)
    zero((K*P+P*K.T)/2-2*K-s.diag(2*K[0,0],-2*K[1,1]))
    zero((K[0,0]/y)-N*b*f/J**4)
    zero((K[1,1]/y)-N*b)
    zero(-N*Z*J/y+N*b*J)
    print('PASS scaled original centre graph, regular quadratic remainder and y^4 energy cancellation')


def volterra():
    r,t=s.symbols('r t',positive=True)
    for dim in (2,5):
        for k in range(9):
            # Exact regular inverse on monomials: D_+ = d_r+(d-1)/r.
            u=r**(k+1)/s.Integer(dim+k)
            zero(s.diff(u,r)+(dim-1)*u/r-r**k)
            zero(s.integrate(t**(dim-1+k),(t,0,1))*r**k-u/r)
        for p in (2,3,6):
            zero(s.integrate(t**(dim-1-s.Rational(dim,p)),(t,0,1))-1/(dim-s.Rational(dim,p)))
        # weighted primitive improves p -> q if q*(d/p-1)<d.
        for p,qq in ((2,3),(3,6)):
            assert qq*(s.Rational(dim,p)-1)<dim
        assert 6>dim
    for dim in (2,5):
        for p in (2,3,6):
            assert 3-s.Rational(dim,p)>0  # centre mass H in d=5
    # Correct wall jet: no even/odd reflection assumed.
    zero(s.diff(r,r,2)+s.diff(r,r)/r-1/r)
    eps=s.symbols('eps',positive=True)
    assert s.limit(s.integrate(1/r,(r,eps,1)),eps,0,dir='+')==s.oo
    # At most one high jet in every differentiated product.
    for order in range(12,33):
        low=(order+1)//2
        assert order-3>=low+1
        assert order<2*(low+1)
    print('PASS exact regular inverses, weighted Lp constants, three-stage exponent and derivative budgets')


def port():
    # Energy normalized incoming and outgoing variables in the actual
    # moving master velocity/traction coordinates (p_dot, conormal).
    T,Q,v=s.symbols('T Q v',real=True)
    p=T+v*Q; c=Q+v*T
    plus=(p+c)/s.sqrt(2); minus=(p-c)/s.sqrt(2)
    zero(p*c-(plus**2-minus**2)/2)
    zero(plus-(1+v)*(T+Q)/s.sqrt(2))
    zero(minus-(1-v)*(T-Q)/s.sqrt(2))
    # Same source pairing cancels only after signed traction continuity.
    pi,ci,ce=s.symbols('pi ci ce',real=True)
    zero(pi*ci-pi*ce-pi*(ci-ce))
    assert (pi*(ci-ce)).subs({pi:1,ci:2,ce:1})!=0
    # General frozen characteristic graph: orthogonal scattering cancels
    # flux; a kernel/extra residual cannot be deleted without an estimate.
    x=s.Matrix(s.symbols('x:2')); R=s.Matrix([[s.Rational(3,5),-s.Rational(4,5)],[s.Rational(4,5),s.Rational(3,5)]])
    zero(R.T*R-s.eye(2));zero((x.T*R.T*R*x-x.T*x)[0])
    print('PASS moving signed port and conditional energy-preserving trace coupling')


if __name__=='__main__':
    scaled_centre(); volterra(); port()
