"""Coupled causal energy comparator. Synthetic only; no planetary admission."""
import numpy as np
from solar_earth_p0_terminal import terminal

def assemble(M,H,J,B,T,G,K):
    # Planet effort x, load storage effort z. I=G B^T x+T z.
    # M xdot=(J-H)x-B I+f; K zdot=T^T B^T x-z.
    M,H,J,B,T,G,K=map(np.asarray,(M,H,J,B,T,G,K))
    for a in (M,H,G,K):
        if not np.allclose(a,a.T) or np.linalg.eigvalsh(a).min()<=0:
            raise ValueError("strict symmetric metric/loss required")
    if not np.allclose(J,-J.T): raise ValueError("exchange not skew")
    n=len(M); m=len(K)
    zero=np.zeros((n,m))
    S=np.block([[M,zero],[zero.T,K]])
    D=np.block([[H+B@G@B.T,zero],[zero.T,np.eye(m)]])
    Q=np.block([[J,-B@T],[T.T@B.T,np.zeros((m,m))]])
    return S,D,Q

def midpoint(S,D,Q,x,f,dt):
    if dt<=0: raise ValueError("positive step required")
    A=Q-D
    y=np.linalg.solve(S-dt*A/2,(S+dt*A/2)@x+dt*f)
    v=(x+y)/2
    return y,dt*(v@f),dt*(v@D@v)

def spectral(M,H,J,B,T,G,K,C,omega):
    A=H-J+1j*omega*M
    Z,U,R,star,V,pmax=terminal(A,B,C)
    L=G+T@np.linalg.solve(np.eye(len(K))+1j*omega*K,T.T)
    V=np.linalg.solve(A+B@L@B.T,C)
    I=L@B.T@V
    actual=np.vdot(B.T@V,I).real
    gap=np.vdot(I-star,R@(I-star)).real
    return actual,pmax,gap,V,I

def selftest():
    rng=np.random.default_rng(369); checks=0
    for n in (3,5,8):
      for k in range(16):
        X=rng.normal(size=(n,n)); M=X.T@X+np.eye(n)
        H=np.eye(n); J=X-X.T; B=rng.normal(size=(n,2))
        T=rng.normal(size=(2,2)); G=np.eye(2); K=np.diag([1.,2.])
        S,D,Q=assemble(M,H,J,B,T,G,K)
        assert np.allclose(Q,-Q.T); checks+=1
        C=rng.normal(size=(n,3))
        for w in (0.,.1,1.,10.):
          p,u,g,V,I=spectral(M,H,J,B,T,G,K,C,w)
          assert p>=-1e-10 and np.isclose(p+g,u); checks+=1
          f=np.vstack([C,np.zeros((2,3))])
          v=np.linalg.solve(D-Q+1j*w*S,f)
          assert np.allclose(v[:n],V); checks+=1
        x=rng.normal(size=n+2); f=rng.normal(size=n+2)
        y,a,b=midpoint(S,D,Q,x,f,.1)
        assert np.isclose((y@S@y-x@S@x)/2,a-b); checks+=1
        z,_,_=midpoint(S,D,Q,x,np.zeros_like(x),.1)
        assert z@S@z < x@S@x; checks+=1
    print(f"{checks}/{checks} synthetic coupled controls PASS")
if __name__=="__main__": selftest()


def metric_midpoint(S0,S1,D,Q,L,x,fn,fc,dt):
    """Endpoint effort chart for a prescribed symmetric storage change.

    S1*y-S0*x=dt*((Q-D-L)*mid+fn+fc).  Signed modulation work
    is distinct from actuator input cost. No physical control law implied.
    """
    S0,S1,D,Q,L,x,fn,fc=map(lambda a:np.asarray(a,float),(S0,S1,D,Q,L,x,fn,fc))
    n=len(x)
    if not np.isfinite(dt) or dt<=0 or x.shape!=(n,) or fn.shape!=(n,) or fc.shape!=(n,):
        raise ValueError('step support')
    if not all(a.shape==(n,n) for a in (S0,S1,D,Q,L)) or not all(np.isfinite(a).all() for a in (S0,S1,D,Q,L,x,fn,fc)):
        raise ValueError('operator support')
    for a in (S0,S1,D,L):
        if not np.allclose(a,a.T) or np.linalg.eigvalsh(a).min()<0: raise ValueError('unpaid positive metric/loss')
    if min(np.linalg.eigvalsh(S0).min(),np.linalg.eigvalsh(S1).min())<=0 or not np.allclose(Q,-Q.T):
        raise ValueError('unpaid storage or skew exchange')
    A=Q-D-L;y=np.linalg.solve(S1-dt*A/2,(S0+dt*A/2)@x+dt*(fn+fc));m=(x+y)/2
    natural=dt*(m@fn);controller=dt*(m@fc);modulation=-.5*(x@(S1-S0)@y)
    loss=dt*(m@D@m);useful=dt*(m@L@m);delta=.5*(y@S1@y-x@S0@x)
    residual=delta+loss+useful-natural-controller-modulation
    return dict(state=y,natural=float(natural),controller=float(controller),modulation=float(modulation),loss=float(loss),useful=float(useful),storage=float(delta),residual=float(residual))
