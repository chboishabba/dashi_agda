"""Joint same-separator finite Wilson diagnostic; no continuum or mixing claim."""
import json
import numpy as np
from check_ym_p408_long_range import mul,plaq,staple,draw
from scipy.special import ive

def marks(U,mask,beta):
    S=staple(U,1); r=np.linalg.norm(S,axis=-1); b=beta*r
    m=np.zeros_like(b); nz=b>1e-8
    m[nz]=ive(2,b[nz])/ive(1,b[nz]);m[~nz]=b[~nz]/4
    V=U.copy();V[1][mask]=(S*(m/np.maximum(r,1e-300))[...,None])[mask]
    def read(W):return sum((1-plaq(W,1,j)).mean(axis=(1,2,3)) for j in (2,3))/2
    return np.array([read(U),read(V)])

def run(T,beta,seed,L=4,burn=32,outer=12,inner=6):
    rng=np.random.default_rng(seed);shape=(T,L,L,L);coords=np.indices(shape);par=coords.sum(0)%2
    mask=(coords[0]+coords[2]+coords[3])%2==0
    U=rng.normal(size=(4,*shape,4));U/=np.linalg.norm(U,axis=-1)[...,None]
    s=T//2;t=T//8;k=2
    boundary=(coords[0]==0)|(coords[0]==s)
    def sweep(W,frozen=False):
        for i in range(4):
            for color in (0,1):
                m=par==color
                if frozen and i!=0:m=m&~boundary
                S=staple(W,i)[m];r=np.linalg.norm(S,axis=1);n=S/np.maximum(r,1e-300)[:,None];n[r==0]=[1,0,0,0]
                W[i][m]=mul(n,draw(rng,beta*r))
    def differences(M):
        a=[]
        for sign in (1,-1):
            ix=lambda d:(sign*d)%T
            u=lambda d:M[:,ix(d)]-M[:,ix(d+k)]
            a.append(np.stack([u(t),u(t-k//2)-u(t+k//2)],axis=-1))
        return np.array(a)
    rows=[]
    for i in range(burn):sweep(U)
    for i in range(outer):
        for _ in range(2):sweep(U)
        W=U.copy();B=W[1:][:,boundary].copy();A=[]
        for j in range(inner):
            sweep(W,True);assert np.array_equal(W[1:][:,boundary],B)
            A.append(differences(marks(W,mask,beta)))
        A=np.array(A)
        first=A[0,0]*A[0,1]
        pooled=A[:,0].mean(0)*A[:,1].mean(0)
        rows.append(np.array([first,pooled]))
    X=np.array(rows);q=.8;Q=(1-q)**2*X[...,0]-q*X[...,1];Y=np.concatenate([X,Q[...,None]],axis=-1)
    res=[]
    for m,method in enumerate(['single-pair','pooled-half-path']):
        for n,mark in enumerate(['raw','conditional-mean']):
            v=Y[:,m,n,:];b=v.reshape(6,-1,3).mean(1)
            res.append(dict(method=method,mark=mark,mean=v.mean(0).tolist(),batch_se=(b.std(0,ddof=1)/np.sqrt(6)).tolist(),sample_sd=v.std(0,ddof=1).tolist()))
    return dict(T=T,L=L,beta=beta,seed=seed,burn=burn,outer=outer,inner=inner,depth=t,step=k,quarter_separation=2*t,columns=['D','E','Q'],rows=res)

if __name__=='__main__':
    for T,beta,seed in [(16,2.3,511),(32,2.3,512),(32,2.6,513)]:
        print(json.dumps(run(T,beta,seed)),flush=True)
