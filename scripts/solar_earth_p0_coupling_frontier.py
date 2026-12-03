"""Unrestricted passive coupling relaxation at one frequency, not Earth design.
K is a free algebraic variable; physical geometry, cost and broadband causality unpaid.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from solar_earth_p0_source_backreaction import solve


def geometry(H,R,D):
    H,R,D=map(lambda x:np.asarray(x,complex),(H,R,D))
    n=len(H)
    for a in (H,R,D):
        if a.shape!=(n,n) or not np.isfinite(a).all() or not np.allclose(a,a.conj().T):
            raise ValueError('invalid Hermitian geometry')
    if min(np.linalg.eigvalsh(H).min(),np.linalg.eigvalsh(R).min())<0:
        raise ValueError('passivity required')
    d,V=np.linalg.eigh(H+R)
    if d.min()<=0: raise ValueError('reopen lossless subspace')
    T=(V/np.sqrt(d))@V.conj().T
    return H,R,D,T,T@R@T,T@D@T


def direction(H,R,D,u,P=1.):
    H,R,D,T,F,G=geometry(H,R,D)
    u=np.asarray(u,complex)
    if not np.isfinite(P) or P<=0 or u.shape!=(len(H),) or not np.isfinite(u).all() or np.linalg.norm(u)==0:
        raise ValueError('invalid direction or incident power')
    u=u/np.linalg.norm(u)
    r=float(np.vdot(u,F@u).real); d=float(np.vdot(u,G@u).real)
    rho=2*P/(1+np.hypot(1.,d))
    x=np.sqrt(rho)*T@u
    # Rank-one algebraic coupling witness for a=sqrt(P), at the maximal radius.
    a=np.sqrt(P); z=a-1j*(rho*d)/(2*a)
    K=((H+R+1j*D)@x/(2*a-z))[:,None]
    return dict(fraction=rho*r/P,state=x,K=K,admitted=rho,
                physical_admission=False)


def frontier(H,R,D):
    H,R,D,T,F,G=geometry(H,R,D)
    # Exact relaxation: max over unit u of 2*r/(1+sqrt(1+d*d)).
    # For trial q, max_u min_v [r-q*(1+v*d+sqrt(1-v*v))/2]
    # <= min_v lambda_max(F-q*v*G/2)-q*(1+sqrt(1-v*v))/2.
    # Any negative dual witness excludes q, even if minimizer inaccurate.
    _,V=np.linalg.eigh(F); best=direction(H,R,D,V[:,-1]); lo=best['fraction']
    hi=min(1.,float(np.linalg.eigvalsh(F).max()))
    for _ in range(48):
        q=(lo+hi)/2
        if hi-lo<1e-10: break
        def dual(v):
            return float(np.linalg.eigvalsh(F-q*v*G/2).max()-q*(1+np.sqrt(max(0.,1-v*v)))/2)
        opt=minimize_scalar(dual,bounds=(-1.,1.),method='bounded',options={'xatol':1e-13})
        v=float(opt.x); eig,U=np.linalg.eigh(F-q*v*G/2)
        # At a degenerate top face choose a mixture with the required detuning.
        B=U[:,eig>=eig[-1]-1e-8*max(1.,abs(eig[-1]))]
        ds,Z=np.linalg.eigh(B.conj().T@G@B)
        target=v/np.sqrt(max(1e-30,1-v*v))
        t=np.clip((target-ds[0])/(ds[-1]-ds[0]),0.,1.) if ds[-1]>ds[0] else 0.
        mixture=B@(np.sqrt(1-t)*Z[:,0]+np.sqrt(t)*Z[:,-1])
        for u in [*U.T,mixture]:
            cand=direction(H,R,D,u)
            if cand['fraction']>best['fraction']: best=cand
        lo=best['fraction']
        if dual(v)<-1e-12: hi=max(lo,q)
        elif lo>=q: continue
        else: break
    return dict(lower=lo,upper=hi,witness=best,physical_admission=False,
                interval_certified=False)


def covariance_cap(Q,q,rank):
    Q=np.asarray(Q,complex)
    if Q.ndim!=2 or Q.shape[0]!=Q.shape[1] or not np.isfinite(Q).all() or not np.allclose(Q,Q.conj().T) or not 0<=q<=1 or not isinstance(rank,int) or not 0<=rank<=len(Q):
        raise ValueError('invalid covariance scope')
    d=np.linalg.eigvalsh(Q)
    if d.min()<0: raise ValueError('nonpositive covariance')
    return float(q*d[::-1][:rank].sum())


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        n=3; X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        H=X.conj().T@X+np.eye(n); R=np.diag(rng.uniform(.1,3,n)); D=X+X.conj().T
        out=frontier(H,R,D); w=out['witness']; K=w['K']
        z=solve(np.eye(n),H,-1j*D,R,K,np.ones((1,1)),0.)
        err=abs(z['receiver']-out['lower']); worst=max(worst,err)
        assert err<1e-9; checks+=1
        assert np.isclose(z['admitted'],w['admitted']); checks+=1
        assert out['lower']<=out['upper']+1e-10; checks+=1
        for i in range(8):
            k=rng.normal(size=(n,2))+1j*rng.normal(size=(n,2))
            zz=solve(np.eye(n),H,-1j*D,R,k,np.eye(2),0.)
            W=zz['transfer']; assert np.linalg.eigvalsh(W).max()<=out['upper']+1e-8; checks+=1
            assert np.trace(W).real<=covariance_cap(np.eye(2),out['upper'],2)+1e-8; checks+=1
    for d in (0.,.1,1.,10.):
        o=frontier([[.3]],[[.7]],[[d]])
        assert np.isclose(o['lower'],1.4/(1+np.hypot(1,d))); checks+=1
    # Degenerate top face: a coherent superposition cancels detuning.
    o=frontier(np.eye(2)*.3,np.eye(2)*.7,np.diag([-4.,4.]))
    assert np.isclose(o['lower'],.7) and np.isclose(o['upper'],.7); checks+=1
    print(f'{checks}/{checks} conditional frontier checks PASS; witness residual {worst:.3g}')

if __name__=='__main__': selftest()
