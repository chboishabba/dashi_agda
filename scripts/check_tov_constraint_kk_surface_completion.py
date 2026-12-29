"""W11.11 original constraint and circle-lift algebra; no physical evolution."""
import sympy as s


def zero(x):
    assert s.cancel(s.expand(x)) == 0, x


def constraint():
    p,S,V,c=s.symbols('p S V c',real=True)
    # p is the conformal factor, not pressure. Repair X=(p^-4-1)I.
    rho=p**-4*S+V+3*c*(p**-4-1)**2
    g=p**5*rho
    zero(g.diff(p).subs(p,1)-S-5*V)
    zero(g.diff(p,2).subs(p,1)-20*V-96*c)
    # Static lapse ground-state transform with arbitrary smooth coefficient.
    r=s.symbols('r',positive=True)
    N,v,A=[s.Function(x)(r) for x in ('N','v','A')]
    zero(A*s.diff(N*v,r)**2+N*v**2*s.diff(A*s.diff(N,r),r)-A*N**2*s.diff(v,r)**2-s.diff(A*N*s.diff(N,r)*v**2,r))
    # Momentum correction: flat trace-free York symbol, no scalar trace kinetic.
    n=s.Matrix(s.symbols('n:3',real=True)); X=s.Matrix(s.symbols('x:3',real=True))
    L=n*X.T+X*n.T-2*n.dot(X)*s.eye(3)/3
    zero(s.trace(L*L)-2*n.dot(n)*X.dot(X)-s.Rational(2,3)*n.dot(X)**2)
    # Exponents of layer norms: w v ~ k^-1 on thickness k^-1.
    assert 2*(-1-s.Rational(5,6))==-s.Rational(11,3)
    print('PASS exact nonlinear conformal source jet, lapse factorization and maximal York kinetic scale')


def circle():
    # x=1/radius^2 in units b0=n=1. E-frame B_J=b*B_E.
    x,b,S,V,c,L,Q=s.symbols('x b S V c L Q',positive=True)
    # W4= S+V+c*(Q-2L+6)/2 (Q= (tr B)^2-tr B^2,
    # L=2 tr B, for three normalized material dimensions).
    W4=S+V+c*(Q-2*L+6)/2
    # W5(X,B)=b W4(B/b), b=X^-1/2. Evaluate on A=0, X=b^-2.
    W5=S+V/s.sqrt(x)+c*(s.sqrt(x)*Q-2*L+6/s.sqrt(x))/2
    # A bare scalar action has p5=-rho, T4=2S-4rho; product condition fails by V.
    zero(-(S+V)-(2*S-4*(S+V))/2-V)
    E=S+c*(Q-L) # B:W_B, for W4
    zero((2*x*W5.diff(x)).subs(x,1)-(E-W4))
    zero((2*x*W5.diff(x)-W5).subs(x,1)-(2*E-4*W4)/2)
    # Einstein frame density scales as b^-1 and strain as b.
    reduced=s.simplify(W5.subs({S:b*S,L:b*L,Q:b*b*Q,x:b**-2},simultaneous=True)/b)
    zero(reduced-W4);zero(reduced.diff(b))
    # At actual B0, repair first jet vanishes; V is negative near surface.
    R=s.Rational(21,10); T=s.Rational(13333,3240); rho=2*R
    assert rho-R-2*T<0
    # For x=(n/b)^2+horizontal winding covector square, W_X=-V/2 at B0.
    zero(W5.diff(x).subs({x:1,Q:6,L:6})+V/2)
    print('PASS product vertical Einstein obstruction and explicit compensated zero-mode lift; no radion energy gain')


def tail():
    R,T,C,k,n=s.symbols('R T C k n',real=True)
    # Fourier tail symbol after integrating the signed minor; Hermitian.
    H=s.Matrix([[R*(1+n*n)-C,C*s.I*n],[-C*s.I*n,T*(1+n*n)-C*n*n]])
    # Correct first diagonal R n^2+R-C. Acoustic rank-one lower bound.
    D=s.diag(R,T)*(1+n*n)-H
    assert D==C*s.Matrix([[1,-s.I*n],[s.I*n,n*n]])
    zero(D.det());zero(s.trace(D)-C*(1+n*n))
    for cc in (0,1):
        rr=s.Rational(21,10); tt=s.Rational(13333,3240)
        assert min(rr,tt)-cc>0
        mat=s.Matrix([[2*rr-cc,2*tt-3*cc],[2*tt-3*cc,2*tt-cc]])
        assert mat.det()<0
    print('PASS frozen tail acoustic floor and negative surface Rayleigh discriminator')


if __name__=='__main__':
    constraint();circle();tail()
