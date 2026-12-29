"""Conditional weak-drive DC frontier with actual mean-state correction.
Constant M,D, positive equilibrium Hessian; no physical gravity calibration.
"""
import numpy as np
import sympy as s
from scipy.linalg import eigh, null_space


def dc_frontier(H,M,D,T,r,K,B,w,C=None):
    """Potential third jet T_ijk, receiver r^T x + x^T K x/2.
    Complex accessible first-order amplitude; no independent second-order drive.
    Returns signed response extrema per dissipated power, with source witnesses.
    C constrains first-order state only; second-order guards need separate checks.
    """
    for Q in (H,M,D):
        if not np.allclose(Q,Q.T) or np.linalg.eigvalsh(Q)[0]<=0:raise ValueError('positive block required')
    if w<=0:raise ValueError('positive frequency')
    A=np.linalg.solve(H-w*w*M+1j*w*D,B)
    if C is not None:A=A@null_space(C@A)
    # Quotient redundant accessible directions in state space, not source energy.
    U,S,_=np.linalg.svd(A,full_matrices=False)
    if not len(S) or S[0]==0:raise ValueError('zero accessible state')
    L=U[:,S>1e-12*S[0]]
    if L.shape[1]==0:raise ValueError('zero accessible state')
    F=K-np.einsum('i,ijk->jk',np.linalg.solve(H,r),T)
    Q=L.conj().T@F@L/4
    P=w*w*L.conj().T@D@L/2
    eig,vec=eigh(Q,P)
    X=L@vec
    np.testing.assert_allclose(np.diag(X.conj().T@D@X)*w*w/2,1.,atol=1e-10)
    np.testing.assert_allclose(np.diag(X.conj().T@F@X)/4,eig,atol=1e-10)
    return eig,X,F


def exact():
    # Original same-action quartic donor U=-x^2/2+x^4/4, mass=1,
    # positive stable branches x0=+/-1; homogeneous scalar stress only.
    x,e,w,t=s.symbols('x e w t',real=True);a=s.symbols('a',real=True)
    U=-x*x/2+x**4/4
    for x0 in (-1,1):
        h=s.diff(U,x,2).subs(x,x0);T=s.diff(U,x,3).subs(x,x0)
        z=-T*a*a/(4*h)
        q=x0+e*a*s.cos(t)+e*e*z
        avg=lambda f:s.simplify(s.integrate(s.expand(f).coeff(e,2),(t,0,2*s.pi))/(2*s.pi))
        assert avg(s.diff(U,x).subs(x,q))==0
        assert avg(q)==z
        assert avg(q*q)==s.simplify(a*a/2+2*x0*z)
        # Active homogeneous stress = 2 (dx/dphysical time)^2 - 2 U.
        active=2*w*w*s.diff(q,t)**2-2*U.subs(x,q)
        assert s.simplify(avg(active)-a*a*(w*w-h/2))==0
        assert s.simplify(avg(active).subs(w,s.sqrt(h))-a*a*h/2)==0
        print('quartic equilibrium',x0,'H',h,'T',T,'mean_shift',z,'active_mean_coefficient',avg(active),flush=True)
    # Linear source + quadratic receiver can have opposite rectification sign
    # when the mean-state correction is included (same potential fixture).
    H=np.array([[2.]]);M=np.eye(1);D=np.array([[.1]]);T=np.array([[[6.]]]);r=np.array([2.]);K=np.array([[2.]])
    for w in (1.,np.sqrt(2.),2.):
        eig,amp,F=dc_frontier(H,M,D,T,r,K,np.ones((1,1)),w)
        np.testing.assert_allclose(F,[[-4.]])
        np.testing.assert_allclose(eig,[-20/w**2]);print('unit-power DC response',w,eig.tolist(),flush=True)
    # Two-mode coupled example; illustrative cubic and receiver jets only.
    H=np.array([[4.,-3.],[-3.,9.]]);T=np.zeros((2,2,2));T[0,0,0]=2.;T[1,1,1]=-3.
    M=np.eye(2);D=.1*np.eye(2);r=np.ones(2);K=np.diag([2.,-1.]);B=np.eye(2)
    full,_,_=dc_frontier(H,M,D,T,r,K,B,1.)
    limited,_,_=dc_frontier(H,M,D,T,r,K,B,1.,np.array([[0.,1.]]))
    assert full[0]<=limited[0]<=full[-1]
    print('signed DC per unit power, full',full.tolist(),'constrained',limited.tolist(),flush=True)
    print('PASS mean-state rectification, sign reversal control, passive power and source-subspace restriction')

if __name__=='__main__':exact()
