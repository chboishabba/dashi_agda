"""Finite original SU(2) Wilson retained-action score diagnostic, not L5.
Uses existing original heat-bath helper. All score tilts are on retained Y;
marks retain original conditional mean, not a new classical mark definition.
"""
import json
import numpy as np
from scipy.special import ive
from check_ym_p408_long_range import mul, plaq, staple, draw

def logz(k):
    k=np.asarray(k,dtype=float); out=np.empty_like(k); m=k>1e-5
    out[m]=k[m]+np.log(2*ive(1,k[m])/k[m]);out[~m]=np.log1p(k[~m]**2/8+k[~m]**4/192)
    return out

def mean_ratio(k):
    k=np.asarray(k,dtype=float); out=np.empty_like(k);m=k>1e-5
    out[m]=ive(2,k[m])/ive(1,k[m]);out[~m]=k[~m]/4-k[~m]**3/96
    return out

def score(beta,r):return logz(6*beta)-logz(beta*r)-beta*(6-r)

def read(U,mask,beta):
    S=staple(U,1);r=np.linalg.norm(S,axis=-1);R=score(beta,r[mask]);rr=np.zeros(r.shape);rr[mask]=R
    reg=mask&(r>=3);regscore=np.where(reg,rr,0);roughscore=rr-regscore
    V=U.copy();V[1][mask]=(S*(mean_ratio(beta*r)/np.maximum(r,1e-300))[...,None])[mask]
    m=sum((1-plaq(V,1,j)).mean(axis=(1,2,3)) for j in (2,3))/2
    return beta*m,regscore.sum(axis=(1,2,3)),roughscore.sum(axis=(1,2,3)),float(reg.sum()/mask.sum())

def filtered(m,r,k=1,q=.8):
    def C(j):return m*np.roll(m,-j)
    def D(j):return C(j)-2*C(j+k)+C(j+2*k)
    d=D(r);e=D(r-k)-2*d+D(r+k)
    return (1-q)**2*d-q*e

def chain(T,beta,seed,L=4,burn=32,sweeps=48):
    rng=np.random.default_rng(seed);shape=(T,L,L,L);coords=np.indices(shape);par=coords.sum(0)%2
    mask=(coords[0]+coords[2]+coords[3])%2==0
    U=rng.normal(size=(4,*shape,4));U/=np.linalg.norm(U,axis=-1)[...,None]
    def sweep():
        for i in range(4):
            for color in (0,1):
                m=par==color;S=staple(U,i)[m];r=np.linalg.norm(S,axis=1);n=S/np.maximum(r,1e-300)[:,None];n[r==0]=[1,0,0,0]
                W=mul(n,draw(rng,beta*r));U[i][m]=W
    rows=[]
    for it in range(burn+sweeps):
        sweep()
        if it>=burn:
            m,g,b,frac=read(U,mask,beta);Q=filtered(m,T//4)
            rows.append((Q,g,b,frac))
    return rows

def summarize(rows,T):
    Q=np.array([x[0] for x in rows]);G=np.array([x[1] for x in rows]);B=np.array([x[2] for x in rows]);Y=Q.mean(1);g=G.sum(1);b=B.sum(1);R=g+b
    cov=lambda x,y:float(np.mean((x-x.mean())*(y-y.mean())))
    def lag(S):return np.array([np.mean((Q-Q.mean())*(np.roll(S,-d,axis=1)-S.mean())) for d in range(T)])
    lg,lb=lag(G),lag(B)
    assert abs(lg.sum()-cov(Y,g))<1e-10 and abs(lb.sum()-cov(Y,b))<1e-10
    tilt=[]
    for t in (0,.05,.1,.25,.5,1):
        z=t*(R-R.max());w=np.exp(z);w/=w.sum()
        tilt.append(dict(t=t,Q=float(w@Y),ess=float(1/(w@w)),regular_score=float(w@g),low_staple_score=float(w@b)))
    return dict(Q=float(Y.mean()),regular_cov=cov(Y,g),low_staple_cov=cov(Y,b),total_cov=cov(Y,R),regular_fraction=float(np.mean([x[3] for x in rows])),score_sd=float(R.std()),regular_lag=lg.tolist(),low_staple_lag=lb.tolist(),tilt=tilt)

def validate():
    for beta in (1,2.3,2.6,8,32):
        r=np.linspace(.01,5.99,200); h=1e-5
        assert np.max(np.abs((score(beta,r+h)-score(beta,r-h))/(2*h)-beta*(1-mean_ratio(beta*r))))<2e-7
        assert np.all(score(beta,r)<0) and abs(score(beta,np.array(6.)))<1e-13
    for shape in ((16,4,4,4),(32,4,4,4)):
        c=np.indices(shape);m=(c[0]+c[2]+c[3])%2==0
        for j in (0,2,3):assert np.all(m.astype(int)+np.roll(m,-1,axis=j)==1)
    x=np.random.default_rng(408).normal(size=32)
    assert abs(filtered(x,8).mean()-filtered(x+2,8).mean())<1e-12

if __name__=='__main__':
    validate()
    for T,beta,seed in ((16,2.3,410),(32,2.6,430)):
        chains=[chain(T,beta,seed+s) for s in range(3)]
        print(json.dumps(dict(T=T,L=4,beta=beta,seeds=list(range(seed,seed+3)),burn=32,sweeps=48,pooled=summarize(sum(chains,[]),T),chains=[summarize(x,T) for x in chains])),flush=True)
