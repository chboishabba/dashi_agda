"""W11.7 original static all-parity principal/trace algebra.
Exact source checks, not a coupled PDE or physical acceptance receipt.
"""
import sympy as s


def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(lambda v:s.factor(s.cancel(v)))==s.zeros(*x.shape),x
    else:
        assert s.factor(s.cancel(x))==0,x


def acoustic():
    x=s.symbols('x',real=True)
    lam=s.Rational(1,10); p=lam/(8*s.pi); w=1-x
    f=1-lam*(lam+2)*(x/3-x*x/5)
    rho=(lam+2)*p*w; pr=-p*w*w
    P=(lam+2)*(s.Rational(1,3)-x/5)/2-w*w/2
    pt=pr+x*s.diff(pr,x)+x*lam*(rho+pr)*P/(2*f)
    a=s.cancel((rho+pt)/2); d=s.cancel((rho+pr)/(2*f)); c=p*w/2
    R=s.cancel(d*f/c); T=s.cancel(a/c)
    zero(R-(lam+1+x))
    # Exact tangent ratio; positivity of P is not assumed near the centre.
    zero(T-(lam+1+3*x+x*lam*(lam+2-w)*P/(2*f)))
    assert T.subs(x,1)>4
    # Rational interval bounds on the normalized source stiffnesses.
    def interval(poly,lo,hi):
        aa=bb=s.S.Zero
        for coeff in s.Poly(poly,x).all_coeffs():
            v=[aa*lo,aa*hi,bb*lo,bb*hi];aa,bb=min(v)+coeff,max(v)+coeff
        return aa,bb
    def bounds(expr,lo,hi):
        n,d=s.fraction(s.cancel(expr));a,b=interval(n,lo,hi);c,d=interval(d,lo,hi)
        assert c>0
        v=[a/c,a/d,b/c,b/d];return min(v),max(v)
    rows=[]
    for i in range(256):
        lo,hi=s.Rational(i,256),s.Rational(i+1,256)
        rlo,rhi=bounds(R,lo,hi);tlo,thi=bounds(T,lo,hi)
        assert min(rlo,tlo)>1
        if lo>=s.Rational(15,16):assert min(rlo,tlo)>2
        rows.append((rlo,tlo))
    F=s.Matrix(3,3,lambda i,j:s.Symbol('F%d%d'%(i,j),real=True)); c0=s.symbols('c',positive=True)
    D=F+F.T
    repair=c0*(s.trace(D)**2-s.trace(D*D))
    norm=s.trace(F.T*F); tr=s.trace(F)
    zero(repair-2*c0*(tr**2-norm)-2*c0*(tr**2-s.trace(F*F)))
    # Pointwise wall gradient coercivity: repair >= -4c ||F||^2.
    zero(repair+4*c0*norm-4*c0*tr**2-c0*s.trace((F-F.T).T*(F-F.T)))
    n=s.Matrix(s.symbols('n:3',real=True)); u=s.Matrix(s.symbols('u:3',real=True))
    zero(repair.subs(dict(zip(F,n*u.T)),simultaneous=True)-2*c0*((n.dot(u))**2-n.dot(n)*u.dot(u)))
    print('PASS actual normalized stiffness margins, wall full-gradient coercivity, rank-one and null-Lagrangian identities')


def wall():
    # Normal principal rank from actual factored W=w*W_hat. Static
    # orthonormal spacetime frame and normalized target gradient A=I.
    k1,k2,k3,c,q=s.symbols('k1 k2 k3 c q',positive=True)
    e=s.symbols('e',real=True); u=s.Matrix(s.symbols('u:3',real=True)); n=s.Matrix([1,0,0]); I=s.eye(3)
    F=I+e*u*n.T; B=F*F.T; D=B-I; K=s.diag(k1,k2,k3)
    W=s.trace(K*B)+c*(s.trace(D)**2-s.trace(D*D))/2
    H=s.hessian(W,u).diff(e,2).subs(e,0)/2
    zero(H-2*(K-c*(I-n*n.T)))
    # Delta A term times P minus Y times delta W cancels because P^n parallel Y.
    P=2*K*n; Y=q*n
    zero(P*(Y.dot(u))-Y*(P.dot(u)))
    rank=H.subs({k1:3,k2:4,k3:4,c:1});assert rank.det()!=0
    # Actual normalized material weight at wall has a simple normal zero.
    r=s.symbols('r',positive=True); w=1-r*r
    zero(w.diff(r).subs(r,1)+2)
    print('PASS full three-component normal material wall rank and cancellation of extra normal derivative')


def transmission():
    # Common Gaussian metric h_ab at the boundary, spacelike normal.
    h=s.diag(-2,3,5); hi=h.inv(); A=s.Matrix(3,3,lambda i,j:s.Symbol('A%d%d'%(min(i,j),max(i,j))))
    b=s.Matrix(s.symbols('b:3')); c=s.symbols('c'); T=s.trace(hi*A)
    # Jump in normal derivatives only; tangential jumps vanish if [gamma]=0.
    Hn=s.zeros(4);Hn[0,0]=c;Hn[0,1:]=b.T;Hn[1:,0]=b;Hn[1:,1:]=A
    g=s.diag(1,-2,3,5);gi=g.inv(); k=s.Matrix([1,0,0,0]);
    C=Hn*gi*k-k*s.trace(gi*Hn)/2
    zero(C[0]-(c-T)/2);zero(C[1:,:]-b)
    # Moved Israel equality gives A=0; harmonic constraint continuity
    # then forces all remaining derivative jumps to vanish.
    jac=s.Matrix([*list(A.extract([0,1,2],[0,1,2])),*list(C)]).jacobian([*sorted(set(A),key=str),*list(b),c])
    assert jac.rank()==10
    # Nonzero normal derivative of material stress is tangential in both
    # indices when background stress vanishes and its divergence is zero.
    Tn=s.Matrix(4,4,lambda i,j:s.Symbol('t%d%d'%(min(i,j),max(i,j))))
    phi=s.symbols('phi'); delta=-phi*Tn
    zero((delta*gi*k).subs(dict.fromkeys(list(Tn[:,0]),0)))
    assert (delta*gi*k)[1]!=0
    print('PASS full ten-component harmonic/Israel normal-jet rank and no-delta Ward source condition')


if __name__=='__main__':
    acoustic(); wall(); transmission()
