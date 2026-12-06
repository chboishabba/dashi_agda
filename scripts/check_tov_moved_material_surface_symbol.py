"""Original fixed-label moved material Hessian and surface-layer test.
Exact algebra, not a coupled Einstein spectral or physical stability result.
"""
import sympy as s


def zero(q):
    assert s.expand(q)==0, s.factor(q)


def main():
    F=s.Matrix(3,3,s.symbols('F:9',real=True)); I=s.eye(3)
    R,T,U,c,W=s.symbols('R T U c W',real=True)
    K=s.diag(R,T,U); tr=s.trace; e=s.Symbol('e')
    # Inverse deformation and volume through order two, fixed target labels.
    G=I-e*F+e**2*F*F
    B1=-(F+F.T); B2=F*F+F*F.T+F.T*F.T
    assert (G*(I+e*F)-I).applyfunc(lambda x:s.expand(x).coeff(e,2))==s.zeros(3)
    det2=(tr(F)**2-tr(F*F))/2
    zero((I+e*F).det().expand().coeff(e,2)-det2)
    repair=c*(tr(B1)**2-tr(B1*B1))
    Q=2*tr(K*B2)-4*tr(F)*tr(K*F)+2*W*det2+repair
    Qe=2*tr(F.T*K*F)+repair
    delta=4*(tr(K*F*F)-tr(F)*tr(K*F))+W*(tr(F)**2-tr(F*F))
    zero(Q-Qe-delta)
    n=s.Matrix(s.symbols('n:3'));u=s.Matrix(s.symbols('u:3'))
    zero(delta.subs(dict(zip(F,u*n.T)),simultaneous=True))
    # Source at actual static wall, ratios to c_ref=p(1-x)/2.
    x=s.Symbol('x'); lam=s.Rational(1,10); w=1-x
    f=1-lam*(lam+2)*(x/3-x*x/5)
    P=(lam+2)*(s.Rational(1,3)-x/5)/2-w*w/2
    R0=(1+lam+x).subs(x,1)
    T0=(1+lam+3*x+x*lam*(lam+2-w)*P/(2*f)).subs(x,1)
    W0=2*(lam+2)
    assert (R0,T0,W0)==(s.Rational(21,10),s.Rational(13333,3240),s.Rational(21,5))
    # z inward normal, theta tangent. u_n=a(z) cos(theta), u_t=b(z) sin(theta).
    a,b,ap,bp,k=s.symbols('a b ap bp k',real=True)
    C,S=s.symbols('C S',real=True)
    G2=s.Matrix([[ap*C,-k*a*S,0],[bp*S,k*b*C,0],[0,0,0]])
    q=s.expand(Q.subs(dict(zip(F,G2)),simultaneous=True))
    q=s.expand(q.subs({C**2:s.Rational(1,2),S**2:s.Rational(1,2),C*S:0}).subs({W:2*R,U:T}))
    expect=R*ap**2+T*k*k*b*b+(R-c)*k*k*a*a+(T-c)*bp*bp+(-2*T+4*c)*k*ap*b+(-2*T+2*c)*k*a*bp
    zero(q-expect)
    z=s.Symbol('z',positive=True); A,B=s.symbols('A B',real=True)
    layer=s.expand(q.subs({a:A,b:B,ap:-A,bp:-B,k:1},simultaneous=True))
    mat=s.hessian(layer,(A,B))/2
    assert mat==s.Matrix([[2*R-c,2*T-3*c],[2*T-3*c,2*T-c]])
    for cc in (0,1):
        M=mat.subs({R:R0,T:T0,c:cc})
        assert M.det()<0 and M[0,0]>0 and M[1,1]>0
        assert (s.Matrix([[1,-1]])*M*s.Matrix([1,-1]))[0]<0
        opt=s.Matrix([1,-M[0,1]/M[1,1]])
        assert (opt.T*M*opt)[0]<0
        print('action',cc,'matrix',list(M),'det',M.det(),'equal', (s.Matrix([[1,-1]])*M*s.Matrix([1,-1]))[0])
    assert s.integrate(z*s.exp(-2*z),(z,0,s.oo))==s.Rational(1,4)
    print('PASS fixed-label Hessian, null-minor difference, literal wall coefficients, both negative surface-layer forms')


if __name__=='__main__':main()
