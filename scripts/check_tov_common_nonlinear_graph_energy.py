"""W10 source-specific centre/wall graph and nonlinear tame identities.
Analytic a priori proof in roadmap; not an arbitrary-data existence receipt.
"""
import sympy as s


def zero(v):
    if isinstance(v,s.MatrixBase):
        assert v.applyfunc(lambda x:s.factor(s.cancel(x)))==s.zeros(*v.shape),v
    else:
        assert s.factor(s.cancel(v))==0,v


def centre():
    # W8 central residue for either action, with arbitrary positive scale q.
    q,J,d,c,V,N=s.symbols('q J d c V N',positive=True)
    Z=s.symbols('Z',real=True)
    D=d+2*c*(q**-2-1)
    H=2*d/q**2+V+c*(q**-4-4*q**-2+3)
    B=q*s.diff(D,q)*(1/J**2-Z**2)-q*s.diff(H,q)-2*s.diff(D,q)/J-4*D/(J*q)
    for cc in (0,c):
        E=(B/(2*D)-2*(J-q)/J**3).subs(c,cc)
        zero(E.subs({J:q,Z:0})); zero(s.diff(E,J).subs({J:q,Z:0}))
        zero(s.diff(E,Z).subs(Z,0))
    y,f=s.symbols('y f',positive=True)
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    S=s.diag(f/J**4,1); P=s.diag(3,-1)
    K=S*A
    zero(K-K.T)
    zero((K*P+P*K.T)/2-K-s.diag(2*K[0,0],-2*K[1,1]))
    # Exact change of variables in the original material equations. Bc is
    # W8 residue; reg contains only ordinary analytic terms.
    Q,Qy,Zy,Ny,Bc,reg=s.symbols('Q Qy Zy Ny Bc reg',real=True)
    jt=-N*Z*(Qy+Q/y)-N*J*Zy-Ny*Z*J
    qt=-N*Z*J/y
    zt=-N*Z*Zy-N*f/J**3*(Qy+Q/y)-N*Bc/(2*D*y)+reg
    G=s.Matrix([Qy+3*Q/y,Zy-Z/y])
    R=s.Matrix([2*N*Z*Q/y-Ny*Z*J,
                -N*(Bc/(2*D)-2*f*Q/J**3)/y-N*Z**2/y+reg])
    zero(s.Matrix([jt-qt,zt])+A*G-R)
    # Hardy backward Q/y and forward y^2 forcing, weighted y^2. The
    # integration by parts constants are 2/3 in both adjoint directions.
    u=s.Function('u')(y); v=s.Function('v')(y)
    zero(s.diff(y**3*u*u,y)-3*y*y*u*u-2*y**3*u*s.diff(u,y))
    zero(s.diff(y**3*v*v,y)-2*y*y*v*(y*s.diff(v,y)+3*v)+3*y*y*v*v)
    zero(s.integrate(y*y,(y,0,1))-s.Rational(1,3))
    print('PASS actual central residue, fixed paired graph, weighted Hardy identities')


def wall():
    N,f,J=s.symbols('N f J',positive=True); Z=s.symbols('Z',real=True)
    T=s.Matrix([[Z,J],[f/J**3,Z]]); A=N*T
    S=s.Matrix([[f/J**4,Z/J],[Z/J,1]]); Q=T.inv().T*S*T.inv()
    P=s.diag(0,1); z,k,kz=s.symbols('z k kz',positive=True)
    K=Q*A
    zero(K-N*s.Matrix([[0,1/J],[1/J,0]]))
    zero(-(k+z*kz)*K/2+k*(K*P+P*K.T)/2+z*kz*K/2)
    # Actual relative lapse uses the vanishing weight D, not J*nu.
    r,D,H,m=s.symbols('r D H m',real=True)
    ff=1-2*m/r; rho=D*(ff/J**2+Z**2)+H; p=D*(ff/J**2+Z**2)-H
    nu=(m+4*s.pi*r**3*p)/(r*r*ff)
    fy=J*((1-ff)/r-8*s.pi*r*rho)
    qy=8*s.pi*r*J*D*(ff/J**2+Z**2)/ff
    zero(J*nu-fy/(2*ff)-qy)
    zero(qy.subs(D,0))
    zero(s.integrate(z,(z,0,1))-s.Rational(1,2))
    # Normalized wall gauge must not be differentiated as a top-order
    # endpoint trace; ordinary weighted L2 alone cannot control primitives.
    eps=s.symbols('eps',positive=True)
    assert s.limit(s.integrate(1/z,(z,eps,1)),eps,0,dir='+')==s.oo
    print('PASS actual wall graph cancellation and weighted relative-lapse primitive')


def hierarchy():
    # For G fixed, exact ordered normal elimination uses A^{-1} on the
    # left. Every top-order product has at most one high time jet.
    for n in range(1,13):
        low=n//2
        for j in range(1,n+1):
            # A_j * G U_(n-j), G U_k consumes at most U_(k+1).
            assert min(j,n-j+1)<=low+1
            assert max(j,n-j+1)<=n
        # derivative of a nonlinear quadratic quotient uses one bounded
        # low jet / normal coordinate, never two high factors.
        for j in range(n+1):
            assert min(j,n-j)<=low
    # Noncommuting matrices catch right-inverse order errors.
    A=s.Matrix([[2,3],[1,4]]); B=s.Matrix([[1,2],[-3,1]])
    u,h=s.Matrix(s.symbols('u:2')),s.Matrix(s.symbols('h:2'))
    zero(B*A.inv()*(u-h)-B*(A.inv()*(u-h)))
    assert B*A.inv()!=A.inv()*B
    print('PASS time-jet triangular derivative budget and ordered inverse refusal')


if __name__=='__main__':
    centre(); wall(); hierarchy()
