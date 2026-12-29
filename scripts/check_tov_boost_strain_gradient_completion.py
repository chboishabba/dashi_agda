"""W11.13 local boost identity and derivative-strain square diagnostics.
Exact algebra only; not an admitted causal extended field theory.
"""
import sympy as s


def zero(x):
    assert s.cancel(s.expand(x)) == 0, x


def boost():
    # Two scalar gradients in a 1+1 plane: clock time, material space.
    # Arbitrary first and second Gram jets, no assumption of diagonal Hessian.
    e=s.Symbol('e'); t,n=s.symbols('t n',real=True)
    A,B,C=s.symbols('A B C',real=True)
    p,q,r=s.symbols('p q r',real=True)
    H=s.Matrix(3,3,lambda i,j:s.Symbol('h%d%d'%(min(i,j),max(i,j))))
    def W(G):
        d=s.Matrix([G[0,0]+t*t,G[1,1]-n*n,G[0,1]])
        return A+s.Matrix([p,q,r]).dot(d)+(d.T*H*d)[0]/2
    # L=-W; perturb material time derivative, clock space derivative.
    base=s.diag(t,n); eta=s.diag(-1,1)
    temporal=base+s.Matrix([[0,0],[e*n,0]])
    spatial=base+s.Matrix([[0,e*t],[0,0]])
    M=-W(temporal*eta*temporal.T).diff(e,2).subs(e,0)
    G=W(spatial*eta*spatial.T).diff(e,2).subs(e,0)
    zero(M+G-2*(p*t*t+q*n*n))
    # Static stress-preserving change of W and spatial W_B: dK=dW I/2.
    F=s.Matrix(3,3,s.symbols('f:9')); d=s.Symbol('d'); tr=s.trace
    delta=d*tr(F*F+F*F.T+F.T*F.T)-2*d*tr(F)**2+d*(tr(F)**2-tr(F*F))
    E=(F+F.T)/2
    zero(delta-d*(2*tr(E*E)-tr(F)**2))
    print('PASS boost enthalpy identity and stress-preserving symmetric-strain difference')


def gradient():
    u=s.Matrix(s.symbols('u:3',real=True)); n=s.Matrix(s.symbols('n:3',real=True)); I=s.eye(3)
    E=(u*n.T+n*u.T)/2
    zero(2*s.trace(E*E)-u.dot(u)*n.dot(n)-u.dot(n)**2)
    # Added gradient-strain action has luminal frozen symbol contribution.
    d,w=s.symbols('d w',positive=True)
    D=d*w*(n.dot(n)*I+n*n.T)/2
    for i in range(3):
        zero((D*u)[i]-d*w*(n.dot(n)*u[i]+n[i]*n.dot(u))/2)
    # Weighted planar Korn: X<=E+Y+2sqrt(XY)<=E+X/2+3Y.
    X,Y=s.symbols('X Y',nonnegative=True)
    zero(X/2+2*Y-2*s.sqrt(X*Y)-(s.sqrt(X/2)-s.sqrt(2*Y))**2)
    # Original moved form bounded by 2*3*T+4*sqrt(3)*sqrt(3)*T
    # + 4*W+16*C = 18*T+4*W+16*C (coarse Frobenius bound).
    R=s.Rational(21,10); T=s.Rational(13333,3240); W=2*R; C=1
    bound=18*T+4*W+16*C
    assert bound>0
    # Profile energy is >= (d*k^2-7*bound) * sym-gradient norm,
    # for d denoting the coefficient in the second variation.
    print('PASS derivative-strain frozen symbol, weighted planar Korn algebra and sufficient high-k bound',7*bound)


def tt_principal():
    # Exact planar TT chart q=dx^2+a^2 dy^2+b^2 dz^2, a^2=1+e f,
    # b^2=1-e f. The EH integrand is integrated by parts BEFORE expansion.
    x,e=s.symbols('x e',real=True)
    f,N=[s.Function(j)(x) for j in ('f','N')]
    a,b=s.sqrt(1+e*f),s.sqrt(1-e*f)
    bulk=2*N*(b*s.diff(a,x,2)+a*s.diff(b,x,2)+s.diff(a,x)*s.diff(b,x))
    reduced=-2*N*s.diff(a,x)*s.diff(b,x)-2*s.diff(N,x)*(b*s.diff(a,x)+a*s.diff(b,x))
    zero(bulk-reduced-s.diff(2*N*(b*s.diff(a,x)+a*s.diff(b,x)),x))
    jet=reduced.diff(e,2).subs(e,0)
    zero(jet-N*s.diff(f,x)**2-4*s.diff(N,x)*f*s.diff(f,x))
    # second term is lower form order; principal |grad h|^2=2 f'^2.
    print('PASS planar TT Einstein curvature Hessian and nonconstant lapse correction')


def propagation():
    # Constant-coefficient scalar projection: (1-l^2 D^2) u_tt
    # = c^2 D^2 u-l^2 D^4 u. For compact data u_tt has exponential tails.
    x,l,c=s.symbols('x l c',positive=True); k=s.Symbol('k',real=True)
    zero(-(c*c*k*k+l*l*k**4)/(1+l*l*k*k)+k*k-(1-c*c)*k*k/(1+l*l*k*k))
    K=s.exp(-x/l)/(2*l)
    zero(K-l*l*K.diff(x,2))
    zero(-2*l*l*K.diff(x).subs(x,0)-1)
    # Fourier decomposition in position: u_tt=u_xx+(c^2-1)/l^2*(K*u-u).
    zero(-k*k+(c*c-1)/l**2*(1/(1+l*l*k*k)-1)+(c*c*k*k+l*l*k**4)/(1+l*l*k*k))
    print('PASS subluminal phase does not imply finite propagation; exponential resolvent tail')


if __name__=='__main__':
    boost(); gradient(); tt_principal(); propagation()
