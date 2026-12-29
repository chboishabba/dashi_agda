"""Original SU2 Wilson signed Laplacian checks, not a physical gap proof."""
from pathlib import Path
import importlib.util
from fractions import Fraction as F
import numpy as np
from scipy.integrate import quad

p=Path(__file__).with_name('check_ym_p408_full_spatial_bidi.py')
if not p.exists():p=Path(__file__).with_name('ym_bidi_spatial_score.py')
spec=importlib.util.spec_from_file_location('wilson',p);w=importlib.util.module_from_spec(spec);spec.loader.exec_module(w)
w.L=(4,4,4,12);w.coords=np.indices(w.L);w.parity=[sum(w.coords[j] for j in range(4) if j!=i)%2 for i in range(4)]
w.rng=np.random.default_rng(369);w.beta=2.3
M=w.L[-1];N=3*np.prod(w.L[:3]);q=F(4,5);r=4;k=1
coeff={r+j:(1-q)**2*d-q*e for j,d,e in zip(range(-1,4),(0,1,-2,1,0),(1,-4,6,-4,1))}
assert sum(coeff.values())==0
coeff={j:float(c) for j,c in coeff.items()}

def marks(U):
    A=sum(w.plaq(U,i,j).sum(axis=(0,1,2)) for i in range(3) for j in range(i+1,3))
    T=sum(w.plaq(U,i,3).sum(axis=(0,1,2)) for i in range(3))
    return A,T

def rawq(A):return (w.beta/N)**2*sum(c*np.mean(A*np.roll(A,-j)) for j,c in coeff.items())

def check():
    n=0;worst=0.;U=w.rand((4,)+w.L)
    for s in (0.,.575,1.15,1.725,2.3):
        for _ in range(3):w.update(U,s)
        A,T=marks(U);Q=rawq(A)
        grad=(w.beta/N)**2/M*sum(c*(np.roll(A,-j)+np.roll(A,j)) for j,c in coeff.items())
        S=[w.staple(U,i,s) for i in range(4)]
        # spatial-only staples at actual retained configuration
        beta=w.beta;w.beta=0.;Sx=[w.staple(U,i,1.) for i in range(3)];w.beta=beta
        z=np.array([(U[i]*S[i]).sum(axis=-1).sum(axis=(0,1,2)) for i in range(4)])
        zx=sum((U[i]*Sx[i]).sum(axis=-1).sum(axis=(0,1,2)) for i in range(3))
        assert np.allclose(zx,4*A,atol=1e-10);n+=M
        assert np.allclose(z[:3].sum(axis=0)-.5*(z[3]+np.roll(z[3],1)),4*s*A,atol=1e-10);n+=M
        assert abs(-3*np.dot(grad,zx)+24*Q)<1e-10;n+=1
        # literal conditional quadrature on 24 selected raw links per coupling
        for j in range(24):
            i=j%4;idx=tuple(int(w.rng.integers(d)) for d in w.L);u=U[i][idx].copy();b=S[i][idx];kap=np.linalg.norm(b);axis=b/kap if kap else np.array([1.,0,0,0]);t0=idx[-1]
            v=grad[t0]*Sx[i][idx] if i<3 else np.zeros(4)
            c=Q-np.dot(v,u)
            for _ in range(3):
                u1=w.rand(());U[i][idx]=u1;A1,T1=marks(U)
                assert abs(rawq(A1)-(c+np.dot(v,u1)))<1e-10;n+=1
                assert abs(s*(A1-A).sum()+beta*(T1-T).sum()-np.dot(b,u1-u))<1e-9;n+=1
            U[i][idx]=u
            vaxis=np.dot(v,axis)
            def weight(t):return np.exp(kap*(t-1))*np.sqrt(max(0,1-t*t))
            Z=quad(weight,-1,1,epsabs=1e-12)[0]
            E=lambda f:quad(lambda t:f(t)*weight(t),-1,1,epsabs=1e-12)[0]/Z
            R=lambda t:kap*kap*(1-t*t)-3*kap*t
            err=abs(E(R));assert err<1e-8;n+=1;worst=max(worst,err)
            err=abs(E(lambda t:(c+vaxis*t)*R(t))+3*vaxis*E(lambda t:t));assert err<1e-9;n+=1;worst=max(worst,err)
        print('coupling',s,'Q(raw configuration)',Q,'checks',n,flush=True)
    print('PASS',n,'numerical checks; maximum conditional Ward residual',worst)
if __name__=='__main__':check()
