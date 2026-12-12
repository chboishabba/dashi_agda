"""W11.12 exact phase pairing and universal planar causal-repair witness.
Algebra only; continuum reduced form and physical evolution are separate.
"""
import sympy as s


def zero(x):
    assert s.cancel(s.expand(x)) == 0, x


def phase():
    # Canonical ADM pairing: trace and TT orthogonality (York integration
    # by parts is proved separately), and the original material momentum.
    h=s.Matrix([[1,2,3],[2,4,5],[3,5,-5]])
    P=s.Matrix([[3,1,2],[1,-2,4],[2,4,-1]])
    u=s.Symbol('u'); I=s.eye(3)
    zero(s.trace(P*(h+4*u*I))-s.trace(P*h))
    A=s.Matrix([[2,1,0],[0,3,1],[0,0,4]])
    K=s.diag(2,3,5)
    v=s.Matrix(s.symbols('v:3')); xi=s.Matrix(s.symbols('x:3'))
    p=-2*K*A*v; dy=-A*xi
    zero(p.dot(dy)-2*(v.T*A.T*K*A*xi)[0])
    # Hamiltonian constraint TT source with original metric density jet.
    lap,u,R,rho,S,F,rh,kh=s.symbols('lap u R rho S F rh kh')
    expr=-8*lap-4*R*u-rh-16*s.pi*(F-4*S*u-kh)
    zero(expr.subs(R,16*s.pi*rho)-8*(-lap+8*s.pi*(S-rho)*u-2*s.pi*F-(rh-16*s.pi*kh)/8))
    print('PASS trace-free ADM pairing, material momentum pullback and TT conformal constraint source')


def repair():
    z=s.symbols('z',positive=True)
    R=s.Rational(21,10); T=s.Rational(13333,3240)
    a=4*z*z/25+11*z/25+s.Rational(7,10)
    b=3*z*z/50-s.Rational(61,100)
    ap=s.diff(a,z)-a; bp=s.diff(b,z)-b
    def integ(p):
        return sum(c*s.factorial(j[0]+1)/2**(j[0]+2)
                   for j,c in s.Poly(s.expand(p),z).terms())
    A=integ(ap**2); B=integ(b**2); D=integ(ap*b); E=integ((bp-a)**2)
    assert A>0 and B>0 and D==s.Rational(653,10000)
    assert E==s.Rational(10641,40000) and A*B-D*D>=0
    base=integ(R*ap**2+T*b*b+R*a*a+T*bp*bp-2*T*ap*b-2*T*a*bp)
    assert base==-s.Rational(1358599,64800000)
    assert 4*D-E==-s.Rational(193,40000)
    assert base+R*(4*D-E)==-s.Rational(403037,12960000)
    mass=integ(R*a*a+T*b*b)
    assert mass==s.Rational(198248641,129600000)
    # Rank-one strain correction, x=y positive with t^2=4xy.
    p,q,r,c,m,n=s.symbols('p q r c m n',nonnegative=True)
    x=m*m; y=n*n; t=2*m*n
    zero(-p*x*x-q*y*y+2*r*x*y-c*t*t-(-p*m**4-q*n**4+(2*r-4*c)*m*m*n*n))
    # Cauchy/AMGM certificate for arbitrary diagonal causal softening:
    # -p A-q B+2sqrt(pq)D <= 0 since D^2<=AB.
    a0,b0,p0,q0=s.symbols('a0 b0 p0 q0',nonnegative=True)
    zero(-p0**2*a0**2-q0**2*b0**2+2*p0*q0*a0*b0+(p0*a0-q0*b0)**2)
    print('PASS universal rational profile: bare',base,'repair slope',4*D-E,'mass',mass)
    J=integ((ap**2+b**2)/2+(bp-a)**2/4)
    assert J==s.Rational(28099,160000)
    eta=-base/(4*T*J)
    assert eta==s.Rational(2717198,374643967)
    # Simple timelike-reference cross square has opposite signs on
    # material kinetic and reference spatial-gradient blocks.
    d,v,g=s.symbols('d v g',real=True)
    cross=d*(g-v)**2
    zero(s.diff(cross,v,2)-s.diff(cross,g,2))
    print('PASS planar causal strain envelope; necessary kinetic allowance',eta)
    print('PASS simple timelike-reference cross square sign identity')


if __name__=='__main__':
    phase(); repair()
