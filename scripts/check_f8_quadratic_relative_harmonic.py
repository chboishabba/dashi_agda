"""Ordered quadratic background-relative harmonic covector and gradient.
Poincare relative metric jets; epsilon coefficient convention, no 1/2 factorial.
"""
import numpy as np

ETA=np.diag([-1.,1.,1.,1.,1.])

def connection(z):
    I=np.eye(5);u=I[4]
    return np.array([-(np.outer(I[c],u)+u[c]*I-np.outer(ETA@u,ETA[c]))/z for c in range(5)])

def ordered_gauge(p,q,z):
    H,dH,_=p; G,dG,ddG=q
    C=connection(z);u=np.eye(5)[4]
    K=np.array([dG[c]-C[c].T@G-G@C[c]-2*u[c]*G/z for c in range(5)])
    dK=np.array([[ddG[a,c]-C[c].T@dG[a]-dG[a]@C[c]-2*u[c]*dG[a]/z
                  +u[a]*(C[c].T@G+G@C[c]+2*u[c]*G/z)/z
                  for c in range(5)] for a in range(5)])
    def contract(A,B):
        return -np.einsum('cd,cbd->b',ETA@A@ETA,B)+.5*np.einsum('cd,bcd->b',ETA@A@ETA,B)
    V=contract(H,K)
    dV=np.array([contract(dH[a],K)+contract(H,dK[a]) for a in range(5)])
    cov=dV-np.array([C[a].T@V for a in range(5)])
    return V,(cov+cov.T)/2

def selftest():
    # Independent metric connection expansion in a real non-diagonal jet.
    rng=np.random.default_rng(17)
    sym=lambda A:(A+A.swapaxes(-1,-2))/2
    H=sym(rng.normal(size=(5,5)));G=sym(rng.normal(size=(5,5)))
    dH=sym(rng.normal(size=(5,5,5)));dG=sym(rng.normal(size=(5,5,5)))
    ddH=sym(rng.normal(size=(5,5,5,5)));ddH=(ddH+ddH.swapaxes(0,1))/2
    ddG=sym(rng.normal(size=(5,5,5,5)));ddG=(ddG+ddG.swapaxes(0,1))/2
    p=(H,dH,ddH);q=(G,dG,ddG);z=.83
    def direct(A,dA,z):
        g=ETA/z**2;inv=z*z*ETA;h=A/z**2
        dg=np.zeros((5,5,5));dg[4]=-2*g/z
        dh=dA/z**2;dh[4]-=2*h/z
        def gamma(I,d):return np.einsum('al,lbc->abc',I,(d.transpose(1,0,2)+d.transpose(1,2,0)-d)/2)
        i1=-inv@h@inv;i2=inv@h@inv@h@inv
        c1=gamma(inv,dh)+gamma(i1,dg);c2=gamma(i1,dh)+gamma(i2,dg)
        return g@(np.einsum('bc,abc->a',inv,c2)+np.einsum('bc,abc->a',i1,c1))+h@np.einsum('bc,abc->a',inv,c1)
    V,S=ordered_gauge(p,q,z);W,T=ordered_gauge(q,p,z)
    def mixed(P,Q,z):return direct(P[0]+Q[0],P[1]+Q[1],z)-direct(P[0],P[1],z)-direct(Q[0],Q[1],z)
    np.testing.assert_allclose(V+W,mixed(p,q,z),atol=2e-12)
    eps=1e-5
    def shift(P,a,e):return (P[0]+e*P[1][a]+e*e*P[2][a,a]/2,P[1]+e*P[2][a],P[2])
    dv=np.array([(mixed(shift(p,a,eps),shift(q,a,eps),z+eps*(a==4))-mixed(shift(p,a,-eps),shift(q,a,-eps),z-eps*(a==4)))/(2*eps) for a in range(5)])
    cov=dv-np.array([C.T@(V+W) for C in connection(z)])
    np.testing.assert_allclose(S+T,(cov+cov.T)/2,atol=2e-7,rtol=2e-7)
    # Nonzero quadratic gauge even with diagonal, spatial TT zero-wavevector h.
    A=np.diag([0.,1.,-1.,0.,0.]);dA=np.zeros((5,5,5));dA[0]=A
    v,_=ordered_gauge((A,dA,np.zeros((5,5,5,5))),(A,dA,np.zeros((5,5,5,5))),1.)
    np.testing.assert_allclose(v[0],1.)
    print('PASS independent full-connection cross coefficient, gradient and nonzero TT gauge control')

if __name__=='__main__':selftest()
