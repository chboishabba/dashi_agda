"""Conditional same-action massive reciprocal transmission and passive dynamic budget.
Not a calibrated Earth/material/KK device. All shell lengths normalized by outer radius.
"""
import numpy as np
from scipy.integrate import solve_ivp, quad
from scipy.special import spherical_in, spherical_kn
from scipy.optimize import brentq


def kinetic(x):
    return np.array([[1.,-x],[-x,1+x*x]])


def logder(m,r,regular):
    if m==0:return (1 if regular else -2)/r
    f=spherical_in if regular else spherical_kn
    return m*f(1,m*r,derivative=True)/f(1,m*r)


def shell(x,a=.5,m=(0.,0.),incident=(1.,0.)):
    """l=1, K=I outside and inside, K=G(x) in shell; same positive mass term throughout.
    Incident normalized at outer radius; outgoing decaying homogeneous perturbation.
    A is inner trace; S exterior scattered trace. No prescribed zero second port.
    """
    if not 0<a<1 or min(m)<0:raise ValueError('geometry')
    K=kinetic(x);V=np.diag(np.square(m));Ki=np.linalg.inv(K)
    D0=np.diag([logder(v,a,True) for v in m]);Dr=np.diag([logder(v,1.,True) for v in m]);Dd=np.diag([logder(v,1.,False) for v in m])
    def rhs(r,y):
        u,p=y.reshape(2,2,2);return np.stack((Ki@p/r**2,(2*K+r*r*V)@u)).ravel()
    sol=solve_ivp(rhs,(a,1.),np.stack((np.eye(2),a*a*D0)).ravel(),rtol=2e-10,atol=2e-12,dense_output=True)
    if not sol.success:raise ValueError('transfer failure')
    U,P=sol.y[:,-1].reshape(2,2,2);I=np.asarray(incident,float)
    A=np.linalg.solve(P-Dd@U,(Dr-Dd)@I);S=U@A-I
    np.testing.assert_allclose(P@A,Dr@I+Dd@S,atol=2e-8,rtol=2e-8)
    bare=np.array([a if v==0 else spherical_in(1,v*a)/spherical_in(1,v) for v in m])
    gain=A/bare
    def energy(r):
        u,p=sol.sol(r).reshape(2,2,2)@A;d=Ki@p/r**2
        return (r*r*d@K@d+2*u@K@u+r*r*u@V@u)/2
    work=quad(energy,a,1.,epsabs=1e-10)[0]
    flux=((U@A)@(P@A)-A@(a*a*D0@A))/2
    np.testing.assert_allclose(work,flux,atol=2e-8,rtol=2e-8)
    return gain,S,work


def dynamic(H,M,D,B,R,w,force):
    """Positive reduced linear family; force is source-owned complex amplitude."""
    for K in (H,M,D):
        if not np.allclose(K,K.T) or np.linalg.eigvalsh(K)[0]<=0:raise ValueError('nonpositive block')
    Z=H-w*w*M+1j*w*D;u=np.asarray(force);x=np.linalg.solve(Z,B@u);y=R@x
    P=w*w*np.vdot(x,D@x).real/2
    np.testing.assert_allclose(P,(w*np.vdot(x,B@u).imag)/2,atol=1e-10)
    cap=2*P/w**2*(R@np.linalg.solve(D,R.T))
    assert np.max(np.linalg.eigvalsh(np.outer(y,y.conj())-cap))<1e-9
    E=(np.vdot(x,H@x)+w*w*np.vdot(x,M@x)).real/4
    return y,P,E


def run():
    for a in (.3,.5,.8):
        for x in (0.,1.,3.,6.):
            g,S,E=shell(x,a);f=a**3;t=9/(9+2*(1-f)*x*x)
            np.testing.assert_allclose(g,[t,0],atol=2e-8);np.testing.assert_allclose(S[1],(1-f)*x*t/3,atol=2e-8)
            for m in ((.01,0.),(.3,.2),(1.,0.),(2.,2.)):
                p,d,e=shell(x,a,m);q,h,j=shell(-x,a,m)
                np.testing.assert_allclose(p,q*[1,-1],atol=2e-8);np.testing.assert_allclose(d,h*[1,-1],atol=2e-8);np.testing.assert_allclose(e,j,atol=2e-8)
                if x==0:np.testing.assert_allclose(p,[1,0],atol=2e-8);np.testing.assert_allclose(d,0,atol=2e-8)
    for m in ((0.,0.),(.3,0.),(1.,0.),(2.,2.)):
        x=brentq(lambda x:shell(x,m=m)[0][0]-.6,0,10)
        g,S,E=shell(x,m=m);print('target scalar transmission .6',m,'coupling',x,'margin',np.linalg.eigvalsh(kinetic(x))[0],'scatter',S.tolist(),'shell_energy',E,flush=True)
    H=np.array([[4.,-3.],[-3.,9.]]);M=np.eye(2);D=.1*np.eye(2);B=np.array([[0.],[1.]]);R=np.array([[1.,0.]])
    for w in (.1,1.,2.,3.):dynamic(H,M,D,B,R,w,[1.])
    print('PASS massless original, massive zero-shell and signed controls, boundary flux energy, reverse targets, dynamic work and dual bound')

if __name__=='__main__':run()
