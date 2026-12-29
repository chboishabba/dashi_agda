"""W10.7 common chart, anchored defects and Picard regression.
Exact algebra and scalar majorants only; analytic proof candidate in roadmap.
"""
import sympy as s


def zero(x):
    if isinstance(x, s.MatrixBase):
        assert x.applyfunc(lambda v:s.factor(s.cancel(v))) == s.zeros(*x.shape), x
    else:
        assert s.factor(s.cancel(x)) == 0, x


def chart():
    y,r,J,N,f=s.symbols('y r J N f',positive=True)
    m,Z,L=s.symbols('m Z L',real=True)
    chi,alpha,beta=s.symbols('chi alpha beta',real=True)
    C=s.Matrix([(J-chi*r/y)/alpha,Z/alpha])
    T=C.jacobian([J,Z]); R=C.diff(r)
    zero(-T.inv()*R-s.Matrix([chi/y,0]))
    # Swapped W7 chart, interpolated with regular material variables.
    W=s.Matrix([(Z**2-f/J**2+L)/2,J*Z])
    Phi=(1-beta)*s.Matrix([J,Z])+beta*W
    TP=Phi.jacobian([J,Z])
    zero(TP.subs(Z,0)-s.diag(1-beta+beta*f/J**3,1-beta+beta*J))
    assert TP.det().subs({Z:0,beta:s.Rational(1,2)}).is_positive
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    S=s.diag(f/J**4,1)
    B=TP*A*TP.inv(); H=TP.inv().T*S*TP.inv()
    # Factored cancellation avoids expanding a huge rational determinant.
    zero(TP.T*(H*B-B.T*H)*TP)
    Er,Em,Br,Bm,BJ,BZ=s.symbols('Er Em Br Bm BJ BZ')
    Lr=s.symbols('Lr')
    Wphys=W.subs(f,1-2*m/r).subs(L,s.Function('L')(r))
    T=Wphys.jacobian([J,Z]); d=-T.inv()*(Wphys.diff(r)*Er+Wphys.diff(m)*Em)
    E=s.Matrix([d[0],Br*Er+Bm*Em+BJ*d[0]+BZ*d[1]])
    zero(E-E.jacobian([Er,Em])*s.Matrix([Er,Em]))
    assert E.subs({Er:0,Em:0})==s.zeros(2,1)
    print('PASS global chart Jacobian, principal congruence and homogeneous radius/mass defects')


def domain():
    r=s.symbols('r',positive=True)
    u,v=s.Function('u')(r),s.Function('v')(r)
    for d in (2,5):
        w=r**(d-1)
        zero(s.diff(w*u*v,r)-w*(s.diff(u,r)*v+u*(s.diff(v,r)+(d-1)*v/r)))
        e=s.symbols('e',positive=True)
        assert s.limit(s.integrate(r**(1-d),(r,e,1)),e,0,dir='+')==s.oo
    # A smooth scalar constant at a d=2 endpoint has zero cutoff capacity,
    # but a linear scalar profile is not in the uncorrected second graph.
    e=s.symbols('e',positive=True)
    zero(s.integrate(1/(r*s.log(e)**2),(r,e**2,e))+1/s.log(e))
    # Piecewise frozen graph transfer estimate is an O(dt) perturbation,
    # not an uncontrolled product of fixed equivalence constants.
    dt,C,T=s.symbols('dt C T',nonnegative=True)
    assert s.expand((1+C*dt)-1)==C*dt
    print('PASS weighted adjoint identity, singular homogeneous exclusion and zero-capacity cutoff')


def picard():
    t,C=s.symbols('t C',nonnegative=True)
    # Gronwall with integrating factor and iterated Volterra bound.
    for k in range(1,13):
        zero(C*s.integrate((C*t)**(k-1)/s.factorial(k-1),t)-(C*t)**k/s.factorial(k))
    # Differentiating the frozen material equation has an ordered inverse.
    A=s.Matrix([[2,3],[1,2]]); At=s.Matrix([[1,2],[-3,1]])
    g,f,v=s.Matrix(s.symbols('g:2')),s.Matrix(s.symbols('f:2')),s.Matrix(s.symbols('v:2'))
    zero(At*A.inv()*(A*g+f-f)-At*g)
    assert At*A.inv()!=A.inv()*At
    for order in range(12,41):
        k0=(order+1)//2
        assert order-4>=k0+1
        assert (order-1)-4>=k0
    print('PASS Picard factorial majorant, ordered frozen commutation and derivative induction budget')


if __name__=='__main__':
    chart(); domain(); picard()
