"""P.59 finite matrix algebra and continuous SU(2) one-link controls.

No full interacting Wilson integration or mass-gap certificate.
"""
import sympy as s
import numpy as np
from scipy.integrate import quad


def run():
    checks = 0
    def check(ok):
        nonlocal checks
        assert ok
        checks += 1
    I = s.I
    J = [s.Matrix([[0,I],[I,0]]),s.Matrix([[0,1],[-1,0]]),s.diag(I,-I)]
    def inner(A,B):
        return s.simplify(s.re(s.trace(A.conjugate().T*B))/A.rows)
    # Reducible faithful representation fundamental plus trivial.
    X = [s.sqrt(s.Rational(3,2))*s.diag(j,s.zeros(1)) for j in J]
    C = -sum((x*x for x in X),s.zeros(3))
    check(C == s.diag(s.Rational(9,2),s.Rational(9,2),0))
    check(inner(s.eye(3),C)==3)
    for i,x in enumerate(X):
        for j,y in enumerate(X):
            check(inner(x,y)==int(i==j))
        check(C*x==x*C)
    # SU(3) normalized fundamental Lie generators, exact Casimir.
    Y=[]
    for i in range(3):
        for j in range(i+1,3):
            A=s.zeros(3);A[i,j]=1;A[j,i]=-1
            B=s.zeros(3);B[i,j]=I;B[j,i]=I
            Y += [s.sqrt(s.Rational(3,2))*A,s.sqrt(s.Rational(3,2))*B]
    Y += [s.sqrt(s.Rational(3,2))*s.diag(I,-I,0),s.diag(I,I,-2*I)/s.sqrt(2)]
    C3=-sum((y*y for y in Y),s.zeros(3))
    check(C3==8*s.eye(3)); check(inner(s.eye(3),C3)==8)
    for i,x in enumerate(Y):
        for j,y in enumerate(Y):
            check(inner(x,y)==int(i==j))
    # Exact means and total variance for a finite product fixture in
    # fundamental+trivial SU(2) embedding. Matrices are unitary group images.
    U=[s.diag(s.eye(2),1),s.diag(J[0],1),s.diag(J[1],1),s.diag(J[2],1)]
    for i in range(1,5):
        w=[s.Rational(i,10),s.Rational(1,5),s.Rational(1,10),s.Rational(7-i,10)]
        v=list(reversed(w)); a=sum((p*u for p,u in zip(w,U)),s.zeros(3)); b=sum((p*u for p,u in zip(v,U)),s.zeros(3))
        ra=s.sqrt(inner(a,a));rb=s.sqrt(inner(b,b));na=a/ra;nb=b/rb
        check(s.simplify(1-inner(a,b)-(1-ra*rb)-ra*rb*(1-inner(na,nb)))==0)
        check(s.simplify(sum(p*q*(1-inner(u,z)) for p,u in zip(w,U) for q,z in zip(v,U))-(1-inner(a,b)))==0)
        check(s.simplify(sum(p*inner(u-a,u-a) for p,u in zip(w,U))-(1-inner(a,a)))==0)
        for u in U:
            for z in U:
                check(s.simplify(inner(u,z)-inner(a,b)-inner(u-a,b)-inner(a,z-b)-inner(u-a,z-b))==0)
        # Casimir common multiplier preserves relative chord up to a bounded quadratic correction.
        T=s.eye(3)-C/s.Integer(100)
        for u in U:
            for z in U:
                d=u-z
                check(s.simplify(inner(d*T,d*T)-inner(d,d)-2*inner(d,d*(T-s.eye(3)))-inner(d*(T-s.eye(3)),d*(T-s.eye(3))))==0)
    exact=checks
    # Actual conditional one-link integral for SU(2), fundamental+adjoint.
    # Six staples at +/- theta along each of three axes; their sum is
    # block-scalar, hence this is an exact central Haar integral, not a model fit.
    # normalized trace: (2 tr-fund-normalized + adjoint trace)/5.
    # q0=t, tr fundamental=2t, tr adjoint=4t^2-1.
    N=6
    for beta in (16.,32.,64.,128.,256.,512.):
        for c in (0.,.5,1.,2.):
            theta=c/np.sqrt(beta)
            A=N*np.cos(theta); B=N*(1+2*np.cos(2*theta))/3
            D=beta*(N-(2*A+3*B)/5)
            # exponent deficit using t=1-y/beta, Haar sqrt(1-t^2) dt
            def weight(y):
                t=1-y/beta
                return np.sqrt(max(0.,y*(2-y/beta)))*np.exp(-(2*A*y+4*B*y*(2-y/beta))/5)
            # split near peak and tail; no infinite-limit replacement.
            def moment(k):
                mid=min(32.,2*beta)
                return quad(lambda y:y**k*weight(y),0,mid,epsabs=1e-12)[0]+quad(lambda y:y**k*weight(y),mid,2*beta,epsabs=1e-12)[0]
            z=moment(0); y=moment(1)/z; y2=moment(2)/z
            rf=1-y/beta; ra=1-8*y/(3*beta)+4*y2/(3*beta**2)
            radius=np.sqrt((2*rf**2+3*ra**2)/5)
            # Casimir eigenvalues 3/2,4 under the normalized metric.
            err=max(abs(rf-(1-3/(4*N*beta))),abs(ra-(1-2/(N*beta))))
            check(err*beta**2/(1+D)<3.)
            check(abs(beta*(1-radius)-3/(2*N))*beta/(1+D)<3.)
            check(radius<=1+1e-13)
    print(f'{exact} exact assertions, {checks-exact} numerical probes PASS')


if __name__=='__main__':
    run()
