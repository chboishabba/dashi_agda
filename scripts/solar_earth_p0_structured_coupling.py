"""Structured coherent-source relaxation. No physical Earth admission.
A single power-normalized input, freely chosen complex coupling in a supplied
subspace with Euclidean norm cap in fixed coordinates; not a broadband design.
"""
import numpy as np


def adj(x):
    return x.conj().T


def radius(delta, c, cap):
    """Maximum admitted fraction on a fixed loss-normalized direction."""
    if not np.isfinite([delta,c,cap]).all() or c<=0 or cap<0:
        raise ValueError('invalid directional geometry')
    end=2/(1+np.hypot(1,delta))
    if cap==0: return 0.
    def need(s):
        b=np.sqrt(max(0.,1-s-(s*delta/2)**2))
        return s*c/(2-s+2*b)
    if need(end)<=cap**2: return end
    lo,hi=0.,end
    for _ in range(64):
        mid=(lo+hi)/2
        if need(mid)<=cap**2: lo=mid
        else: hi=mid
    return lo


def geometry(H,R,D,S):
    H,R,D,S=map(lambda a:np.asarray(a,complex),(H,R,D,S))
    n=len(H)
    if any(a.shape!=(n,n) for a in (H,R,D)) or S.ndim!=2 or S.shape[0]!=n or not S.shape[1]:
        raise ValueError('coordinate mismatch')
    if not all(np.isfinite(a).all() for a in (H,R,D,S)) or not all(np.allclose(a,adj(a)) for a in (H,R,D)):
        raise ValueError('invalid geometry')
    if min(np.linalg.eigvalsh(H).min(),np.linalg.eigvalsh(R).min())<0:
        raise ValueError('passivity required')
    T=H+R; A=T+1j*D
    if np.linalg.eigvalsh(T).min()<=0 or np.linalg.cond(A)>1e12:
        raise ValueError('reopen lossless or ill-conditioned geometry')
    if not np.allclose(adj(S)@S,np.eye(S.shape[1])):
        raise ValueError('orthonormal source support required')
    X=np.linalg.solve(A,S)
    d,V=np.linalg.eigh(adj(X)@T@X)
    if d.min()<=0 or d.min()<1e-12*d.max(): raise ValueError('reopen support metric')
    Y=X@(V/np.sqrt(d))@adj(V)
    F=adj(Y)@R@Y; G=adj(Y)@D@Y; C=adj(A@Y)@(A@Y)
    return A,Y,F,G,C


def witness(A,Y,F,G,C,u,cap,P=1.):
    u=np.asarray(u,complex)
    if u.shape!=(Y.shape[1],) or not np.isfinite(u).all() or np.linalg.norm(u)==0 or not np.isfinite(P) or P<=0:
        raise ValueError('invalid source or direction')
    u=u/np.linalg.norm(u)
    r,d,c=[float(np.vdot(u,M@u).real) for M in (F,G,C)]
    s=radius(d,c,cap); x=np.sqrt(P*s)*Y@u
    b=np.sqrt(P)*complex(np.sqrt(max(0.,1-s-(s*d/2)**2)),s*d/2)
    K=(A@x/(np.sqrt(P)+b))[:,None]
    return dict(fraction=s*r,state=x,K=K,outgoing=b,admitted_fraction=s,physical_admission=False)


def frontier(H,R,D,S,cap):
    A,Y,F,G,C=geometry(H,R,D,S)
    r,V=np.linalg.eigh(F); d,U=np.linalg.eigh(G); c,W=np.linalg.eigh(C)
    dmin=max(0.,d[0],-d[-1]); upper=min(1.,r[-1])*radius(dmin,c[0],cap)
    directions=[*V.T,*U.T,*W.T]
    if d[0]<0<d[-1]:
        p=d[-1]/(d[-1]-d[0]); directions.append(np.sqrt(p)*U[:,0]+np.sqrt(1-p)*U[:,-1])
    best=max((witness(A,Y,F,G,C,u,cap) for u in directions),key=lambda w:w['fraction'])
    return dict(lower=best['fraction'],upper=upper,witness=best,physical_admission=False,interval_certified=False)


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        n=4; Z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        H=Z.conj().T@Z+np.eye(n); R=np.diag(rng.uniform(.1,3,n)); D=Z+adj(Z)
        S=np.linalg.qr(Z[:,:2])[0]; cap=rng.uniform(.01,5.)
        A,Y,F,G,C=geometry(H,R,D,S); out=frontier(H,R,D,S,cap)
        for u in [np.ones(2),*rng.normal(size=(8,2))+1j*rng.normal(size=(8,2))]:
            w=witness(A,Y,F,G,C,u,cap); K=w['K']; x=w['state']
            direct=2*np.linalg.solve(A+K@adj(K),K[:,0]); b=1-(adj(K)@direct)[0]
            err=np.linalg.norm(direct-x); worst=max(worst,err)
            assert err<1e-9; checks+=1
            assert abs(b-w['outgoing'])<1e-9; checks+=1
            assert np.linalg.norm(K)<=cap+1e-9; checks+=1
            assert np.linalg.norm(K-S@(adj(S)@K))<1e-9; checks+=1
            assert abs(1-abs(b)**2-np.vdot(x,(H+R)@x).real)<1e-9; checks+=1
            assert abs(np.vdot(x,R@x).real-w['fraction'])<1e-9; checks+=1
            assert w['fraction']<=out['upper']+1e-9; checks+=1
        assert out['lower']<=out['upper']+1e-9; checks+=1
        # Independent random physically supported coupling alternatives.
        for _ in range(8):
            k=S@(rng.normal(size=2)+1j*rng.normal(size=2)); k*=rng.uniform(0,cap)/np.linalg.norm(k)
            x=2*np.linalg.solve(A+np.outer(k,k.conj()),k)
            assert np.vdot(x,R@x).real<=out['upper']+1e-9; checks+=1
    # One-mode exact constrained critical-coupling comparison.
    for d in (0.,.1,1.,4.):
        for cap in (0.,.1,1.,10.):
            g=min(cap**2,np.hypot(1,d)); expected=4*g*.7/((1+g)**2+d*d)
            out=frontier([[.3]],[[.7]],[[d]],[[1.]],cap)
            assert abs(out['lower']-expected)<1e-10; checks+=1
            assert abs(out['upper']-expected)<1e-10; checks+=1
    print(f'{checks}/{checks} structured coupling checks PASS; worst state residual {worst:.3g}')

if __name__=='__main__': selftest()
