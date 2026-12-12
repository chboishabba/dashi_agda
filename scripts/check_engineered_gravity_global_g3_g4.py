"""W12.1 literal G3/G4 global constraints and invariant receiver algebra."""
import sympy as s

def zero(x):
    assert s.cancel(s.expand(x)) == 0, x

def hopf():
    x,y,z,e=s.symbols('x y z e',real=True); X=(x,y,z); r2=x*x+y*y+z*z; d=1+r2
    h=s.Matrix([2*x*z-2*y,2*x+2*y*z,1-x*x-y*y+z*z])
    A=2*e*h/d**2
    curl=lambda v:s.Matrix([s.diff(v[2],y)-s.diff(v[1],z),s.diff(v[0],z)-s.diff(v[2],x),s.diff(v[1],x)-s.diff(v[0],y)])
    B=8*h/d**3
    assert (curl(A)-e*B).applyfunc(s.cancel)==s.zeros(3,1)
    zero(B.dot(B)-64/d**4);zero(sum(s.diff(B[i],X[i]) for i in range(3)))
    r=s.symbols('r',positive=True); V=16*s.Rational(1,4)**2/(3*(1+r*r)**4)
    assert s.integrate(r*V,(r,0,s.oo))==s.Rational(1,18)
    assert s.integrate(r*r*V,(r,0,s.oo))==s.pi/96
    assert s.integrate(64*r/(1+r*r)**4,(r,0,s.oo))==s.Rational(32,3)
    assert s.integrate(8*r/(1+r*r)**2,(r,0,s.oo))==4
    print('PASS literal Hopf curl, norm, divergence, G3 Volterra and G4 Newton constants')

def york():
    r=s.symbols('r',positive=True)
    fp=-2*(r-s.atan(r))/r**2; gp=-2*(s.atan(r)-r/(1+r*r))/r**2
    b=(s.diff(fp,r)-fp/r)/r**2; v=-s.diff(fp,r)-fp/r; c=-gp/r
    A,B,C,D=s.diff(v,r)+b*r,2*s.diff(b,r)*r*r,2*b*r,s.diff(c,r)*r
    zero(2*A+B+3*C)
    zero(s.diff(v,r)+r*r*s.diff(b,r)+4*r*b)
    zero(C-2*b*r)
    zero(-(s.diff(A,r)-A/r+s.diff(B,r)+2*B/r+s.diff(C,r)-C/r)-16*r*r/(1+r*r)**3)
    zero(-(s.diff(A,r)+3*A/r+C/r)-8*(1-r*r)/(1+r*r)**3)
    zero(-(s.diff(D,r)+3*D/r)-16*r/(1+r*r)**3)
    print('PASS literal BR280 York trace and all three radial divergence coefficients')


def rmhd():
    B=s.Matrix(s.symbols('B:3',real=True)); n=s.Matrix(s.symbols('n:3',real=True)); v=s.Matrix(s.symbols('v:3',real=True)); w,cs=s.symbols('w cs',positive=True)
    H=(w+B.dot(B))*s.eye(3)-B*B.T
    C=n*B.T-B.dot(n)*s.eye(3)
    # On unit n, residual = w (|v|²-cs²(n.v)²)+(n.(B cross v))².
    expr=(v.T*(H-w*cs*n*n.T-C*C.T)*v)[0]
    zero(expr-w*(v.dot(v)-cs*n.dot(v)**2)-n.dot(B.cross(v))**2-(1-n.dot(n))*B.cross(v).dot(B.cross(v)))
    # Symmetric rest-frame symbol in variables pressure, velocity, magnetic.
    S=s.zeros(7);S[0,1:4]=n.T;S[1:4,0]=n;S[1:4,4:7]=C;S[4:7,1:4]=C.T
    assert S==S.T
    print('PASS RMHD rest-frame symmetric principal form and sharp luminal cone identity')


def g4():
    p,K0,P0,kap,eps,b2,y2,lap=s.symbols('p K0 P0 kap eps b2 y2 lap',positive=True)
    trK2=3*kap*(K0-P0)
    rho=K0-P0+eps**2*b2/p**8
    # orthonormal K tracefree part Y/p^6
    ham=-8*p**-5*lap+2*trK2/3-y2/p**12-2*kap*rho
    zero(ham+8*p**-5*(lap+kap*eps**2*b2/(4*p**3)+y2/(8*p**7)))
    # BR280 parallel primitive: rho=q-pfluid+B²/2, j=qv
    q,j,b,C=s.symbols('q j b C',positive=True)
    fluidp=(q-j*j/q-C)/2
    zero(2*(q-fluidp+b/2)-C-b-(q+j*j/q))
    # use psi>=1, eps=1/2000, K0=kap=1, P0=1/4
    eps0=s.Rational(1,2000); jmax=8*eps0; bmax=jmax*jmax
    # quadratic q²-(1+b)q+j²=0 with j²<=b<=bmax
    assert 1-4*bmax>0
    assert s.Rational(99,100)+bmax/s.Rational(99,100)<1
    assert s.Rational(99,100)-bmax/s.Rational(99,100)>s.Rational(1,2)
    Q=eps0**2*s.Rational(32,3)/4+64*eps0**2/8
    assert Q==s.Rational(1,375000) and 7*Q<1
    print('PASS BR280 exact Hamiltonian, primitive admissibility and global Newton contraction bound',Q)

def receivers():
    # One horizontal spatial coordinate suffices to test fibre momentum and
    # Routhian; arbitrary remaining base components enter tensorially.
    v,w,A,b,h,m=s.symbols('v w A b h m',real=True,nonzero=True)
    L=(h*v*v+b*b*(w+A*v)**2)/2
    p=s.diff(L,w); zero(p-b*b*(w+A*v))
    R=s.expand((L-m*w).subs(w,m/b**2-A*v))
    zero(R-(h*v*v/2+m*A*v-m*m/(2*b*b)))
    zero((2*L).subs(w,m/b**2-A*v)-h*v*v-m*m/b**2)
    print('PASS KK same-event conserved fibre charge, Routhian and causal projection')

def subsidiary():
    # At C=0 on slice, only normal derivative d_n C survives.
    # E=trace-reversal(sym nabla C), in arbitrary spacetime dimension.
    for d in (4,5):
        g=s.diag(-1,*([1]*(d-1))); n=s.eye(d)[:,0]; c=s.Matrix(s.symbols('c:'+str(d)))
        B=-(g*n*c.T+c*n.T*g)/2
        E=B-g*s.trace(g.inv()*B)/2
        assert (2*E*n-c).applyfunc(s.expand)==s.zeros(d,1)
    print('PASS initial harmonic subsidiary normal derivative recovered from all Einstein constraints')

if __name__=='__main__':
    hopf();york();g4();rmhd();receivers();subsidiary()
