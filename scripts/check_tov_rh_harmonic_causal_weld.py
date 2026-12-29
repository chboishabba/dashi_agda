"""RH/F8 factorized endpoint graphs and original RW/Zerilli moving energy.
Exact algebra only; analytic estimates and acceptance boundary in roadmap.
"""
import sympy as s


def zero(x):
    assert s.factor(s.cancel(x)) == 0, x


def graphs():
    r=s.symbols('r',positive=True)
    u=s.Function('u')(r)
    D=lambda v,a:s.diff(v,r)+a*v/r
    for dim,l in ((3,1),(2,0)):
        a=-l; b=l+dim-1
        for k,expr in ((l,D(D(u,a),b)),(l+1,D(D(u,b),a))):
            zero(expr-(u.diff(r,2)+(dim-1)*u.diff(r)/r-k*(k+dim-2)*u/r**2))
            v=s.Function('v')(r)
            g=r**k*v
            zero((g.diff(r,2)+(dim-1)*g.diff(r)/r-k*(k+dim-2)*g/r**2)/r**k-v.diff(r,2)-(dim+2*k-1)*v.diff(r)/r)
        v=s.Function('v')(r)
        zero(s.diff(r**(dim-1)*u*v,r)-r**(dim-1)*(D(u,a)*v+u*D(v,b)))
    # Wall parity is NOT a physical boundary condition. r is smooth on
    # the half-line but its 2D scalar lift fails H2 at the origin.
    zero(D(D(r,0),1)-1/r)
    e=s.symbols('e',positive=True)
    assert s.limit(s.integrate(1/r,(r,e,1)),e,0,dir='+')==s.oo
    # W8 normal recurrence retains both independent jet channels.
    n=s.symbols('n',positive=True,integer=True)
    P=s.diag(0,1)
    assert (n*s.eye(2)+P).inv()==s.diag(1/n,1/(n+1))
    print('PASS paired harmonic factors, adjoints, effective dimensions and wall parity refusal')


def exterior():
    sig,om,a,b,c,d=s.symbols('sig om a b c d',real=True)
    z=sig+s.I*om
    zero(s.re(s.conjugate(z)*(a+z*z*b))-sig*(a+(sig*sig+om*om)*b))
    t,x=s.symbols('t x',real=True)
    p=s.Function('p')(t,x); V=s.Function('V')(x); v=s.Function('v')(t)
    T=p.diff(t); Q=p.diff(x); E=(T*T+Q*Q+V*p*p)/2
    J=T*Q; H=(T*T+Q*Q-V*p*p)/2
    wave=p.diff(t,2)-p.diff(x,2)+V*p
    zero(E.diff(t)-J.diff(x)-T*wave)
    zero(J.diff(t)-H.diff(x)-Q*wave-V.diff(x)*p*p/2)
    zero(J+v*H+v*(E+v*J)-(T+v*Q)*(Q+v*T))
    zero((E+v*J).diff(t)-(J+v*H).diff(x)-(T+v*Q)*wave-v.diff(t)*J-v*V.diff(x)*p*p/2)
    # Both potentials from original moving master canonical balance.
    r,M,n=s.symbols('r M n',positive=True); F=1-2*M/r; L=2*(n+1)
    RW=F*(L/r**2-6*M/r**3)
    pol=n*n*(n+1)*r**3+3*n*n*M*r*r+9*n*M*M*r+9*M**3
    Zer=2*F*pol/(r**3*(n*r+3*M)**2)
    y,k=s.symbols('y k',positive=True)
    for pot in (RW,Zer):
        assert s.factor(pot.subs({r:2*M+y,n:2+k})).is_positive
        assert s.factor(pot.subs({r:2*M+y,n:2})).is_positive
    assert s.Poly(3*pol-r*pol.diff(r),r).all_coeffs()==[3*n*n*M,18*M*M*n,27*M**3]
    zero((r*F.diff(r)/F)*F-2*M/r)
    print('PASS rotated resolvent energy, moving velocity-traction and actual potential identities')


if __name__=='__main__':
    graphs(); exterior()
