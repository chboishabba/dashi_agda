"""Original midpoint BC5 via conditional integration; finite diagnostics only."""
import argparse,json
import numpy as np
from scipy.special import ive
from check_ym_directional_force_response import Lattice,mul,inv,unit

def moments(r,ds,v):
    t=np.linalg.norm(r,axis=-1); safe=np.where(t>0,t,1.)
    n=r/safe[...,None]; z=np.sum(n*v,axis=-1); dt=np.sum(n*ds,axis=-1)
    dz=(np.sum(ds*v,axis=-1)-z*dt)/safe
    x=np.maximum(t,.05); m=ive(2,x)/ive(1,x); q=m/x
    mp=1-3*q-m*m; qp=(mp-q)/x
    m=np.where(t<.05,t/4-t**3/96+t**5/1536,m)
    mp=np.where(t<.05,1/4-t*t/32+5*t**4/1536,mp)
    q=np.where(t<.05,1/4-t*t/96+t**4/1536,q)
    qp=np.where(t<.05,-t/48+t**3/384,qp)
    f=m*z; df=mp*dt*z+m*dz
    df=np.where(t==0,np.sum(ds*v,axis=-1)/4,df)
    g=q+(1-4*q)*z*z; dg=qp*dt*(1-4*z*z)+2*(1-4*q)*z*dz
    return f,(4*g-1)/3,df,4*dg/3

def conditioned(lat,U,s,beta,i,k):
    P=lat.plaquettes(U)[3:,...,0]; f=P.copy(); g=(4*P*P-1)/3
    df=np.zeros_like(f); dg=np.zeros_like(g)
    r=lat.staples(U,i,s,beta); ds=lat.staples(U,i,1.,0.)
    a=lat.colors[k]; b=lat.colors[1-k]
    for p,(j,l) in enumerate(lat.pairs[3:]):
        if i not in (j,l):continue
        o=l if i==j else j
        v=mul(mul(U[o,a],U[i,lat.plus[o][a]]),inv(U[o,lat.plus[i][a]]))
        f[p,a],g[p,a],df[p,a],dg[p,a]=moments(r[a],ds[a],v)
        idx=lat.plus[o][b]
        v=mul(mul(inv(U[o,b]),U[i,b]),U[o,lat.plus[i][b]])
        f[p,b],g[p,b],df[p,b],dg[p,b]=moments(r[idx],ds[idx],v)
    n=lat.shape[0]
    return tuple(x.reshape(3,n,-1).mean(axis=(0,2)) for x in (f,g,df,dg))+(float(f.sum()),)

def signed(m,dm,b):
    n=len(m); L=n//2
    assert n%2==0 and b%2==0 and b>0 and L>2*b
    z=np.array([(np.mean(m*np.roll(m,-k)),np.mean(dm*np.roll(m,-k)+m*np.roll(dm,-k))) for k in (L-2*b,L-b,L,L+b,L+2*b)])
    return np.array([[0,1,-2,1,0],[1,-4,6,-4,1]])@z

def check():
    from scipy.integrate import quad
    rng=np.random.default_rng(408);count=0;maxerr=0.
    for t in (0.,.001,.02,.2,1.,6.,30.):
        for z in (-1.,-.3,0.,.7,1.):
            r=np.array([t,0.,0.,0.]);ds=np.array([.7,.4,0.,0.]);v=np.array([z,np.sqrt(1-z*z),0.,0.])
            w=lambda x:np.exp(t*(x-1))*np.sqrt(1-x*x)
            Z=quad(w,-1,1,epsabs=1e-12)[0]
            M=[quad(lambda x:w(x)*x**k,-1,1,epsabs=1e-12)[0]/Z for k in range(4)]
            a=z*M[1];b=z*z*M[2]+(1-z*z)*(1-M[2])/3
            c=.7*z*M[2]+.4*v[1]*(1-M[2])/3-a*.7*M[1]
            d=.7*(z*z*M[3]+(1-z*z)*(M[1]-M[3])/3)+.8*z*v[1]*(M[1]-M[3])/3-b*.7*M[1]
            err=np.max(np.abs(np.array(moments(r,ds,v))-[a,(4*b-1)/3,c,4*d/3]));assert err<1e-8;maxerr=max(maxerr,err);count+=4
    lat=Lattice((12,4,4,4));U=unit(rng,(4,lat.V));s=beta=2.4;h=1e-4
    for i in (1,2,3):
        for k in (0,1):
            a=conditioned(lat,U,s,beta,i,k);p=conditioned(lat,U,s+h,beta,i,k);m=conditioned(lat,U,s-h,beta,i,k)
            for j in (0,1):
                err=np.max(np.abs((p[j]-m[j])/(2*h)-a[j+2]));assert err<1e-8;maxerr=max(maxerr,err);count+=1
                x=signed(a[j],a[j+2],2);y=(signed(p[j],p[j+2],2)[:,0]-signed(m[j],m[j+2],2)[:,0])/(2*h)
                assert np.max(np.abs(x[:,1]-y))<1e-9;count+=2
            W=U.copy();W[i,lat.colors[k]]=unit(rng,(len(lat.colors[k]),));c=conditioned(lat,W,s,beta,i,k)
            for x,y in zip(a,c):assert np.allclose(x,y,rtol=1e-12,atol=1e-10);count+=1
    return count,maxerr

def diagnostic(samples,burn,seed):
    lat=Lattice((12,4,4,4));rng=np.random.default_rng(seed);U=unit(rng,(4,lat.V));s=beta=2.4;rows=[]
    for j in range(burn+samples):
        lat.sweep(U,s,beta,rng)
        if j<burn:continue
        P=lat.plaquettes(U)[3:,...,0];m=P.reshape(3,12,-1).mean(axis=(0,2));g=((4*P*P-1)/3).reshape(3,12,-1).mean(axis=(0,2))
        raw=np.stack([signed(m,0*m,2),signed(g,0*g,2)])[:,:,0];out=[]
        for i in (1,2,3):
            for k in (0,1):
                f,g,df,dg,A=conditioned(lat,U,s,beta,i,k);z=np.stack([signed(f,df,2),signed(g,dg,2)])
                out.append([A,*z[:,:,0].ravel(),*z[:,:,1].ravel()])
        rows.append([*raw.ravel(),*np.array(out).ravel()])
    rows=np.array(rows)
    def stat(x):
        raw=x[:,:4].mean(axis=0);r=x[:,4:].reshape(-1,6,9);A=r[:,:,0];M=r[:,:,1:5];d=r[:,:,5:9]
        deriv=(np.mean((A-A.mean(axis=0))[:,:,None]*(M-M.mean(axis=0)),axis=0)+d.mean(axis=0)).mean(axis=0)
        return np.concatenate((raw,M.mean(axis=(0,1)),deriv))
    k=10;blocks=np.array_split(rows,k);full=stat(rows);jk=np.stack([stat(np.concatenate([b for i,b in enumerate(blocks) if i!=j])) for j in range(k)])
    err=np.sqrt((k-1)/k*np.sum((jk-jk.mean(axis=0))**2,axis=0))
    names=[p+'_'+x for p in ('raw','conditional','derivative') for x in ('fund_D','fund_E','adj_D','adj_E')]
    return dict(shape=lat.shape,b=2,u=1,v=1,s=s,beta=beta,samples=samples,burn=burn,seed=seed,estimate=dict(zip(names,full)),descriptive_block_se=dict(zip(names,err)),warning='Finite numerical diagnostic; no mixing certificate or physical gap.')

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--samples',type=int,default=0);p.add_argument('--burn',type=int,default=400);p.add_argument('--seed',type=int,default=408);a=p.parse_args()
    print('continuous quadrature / field checks:',check(),flush=True)
    if a.samples:print(json.dumps(diagnostic(a.samples,a.burn,a.seed),indent=2),flush=True)
