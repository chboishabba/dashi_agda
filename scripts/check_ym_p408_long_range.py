"""Long-range controls and exploratory finite 4D SU2 Wilson diagnostic."""
import numpy as np
import math, json

def mul(a,b):
    x,y=a[...,0],b[...,0];u,v=a[...,1:],b[...,1:]
    return np.concatenate(((x*y-(u*v).sum(-1))[...,None],x[...,None]*v+y[...,None]*u+np.cross(u,v)),axis=-1)
def inv(a):return a*np.array([1,-1,-1,-1])
def sh(a,d,s=1):return np.roll(a,-s,axis=d)
def plaq(U,i,j):return mul(mul(mul(U[i],sh(U[j],i)),inv(sh(U[i],j))),inv(U[j]))[...,0]
def staple(U,i):
    a=U[i]; S=np.zeros_like(a)
    for j in range(4):
        if j==i:continue
        b=U[j];S+=mul(mul(b,sh(a,j)),inv(sh(b,i)))+sh(mul(mul(inv(b),a),sh(b,i)),j,-1)
    return S
def draw(rng,k):
    z=np.empty(len(k)); ids=np.arange(len(k))
    while len(ids):
        kk=k[ids];small=kk<1; y=np.empty(len(ids));acc=np.zeros(len(ids),bool)
        if small.any():
            a=rng.normal(size=(small.sum(),4));a/=np.linalg.norm(a,axis=1)[:,None];y[small]=1-a[:,0];acc[small]=rng.random(small.sum())<np.exp(-kk[small]*y[small])
        if (~small).any():
            b=rng.gamma(1.5,1/kk[~small]);y[~small]=b;acc[~small]=rng.random(len(b))<np.sqrt(np.maximum(0,1-b/2))
        z[ids[acc]]=1-y[acc];ids=ids[~acc]
    a=rng.normal(size=(len(k),3));a/=np.linalg.norm(a,axis=1)[:,None]
    return np.column_stack((z,a*np.sqrt(np.maximum(0,1-z*z))[:,None]))
def run(T,beta,seed,L=4,burn=32,sweeps=64):
    rng=np.random.default_rng(seed);shape=(T,L,L,L);par=np.indices(shape).sum(0)%2
    U=rng.normal(size=(4,*shape,4));U/=np.linalg.norm(U,axis=-1)[...,None]
    E=lambda:sum((1-plaq(U,i,j)).sum() for i in range(4) for j in range(i+1,4))
    for i in range(4):
        x=(0,0,0,0);old=U[i][x].copy();S=staple(U,i)[x];e=E();new=rng.normal(size=4);new/=np.linalg.norm(new);U[i][x]=new
        assert abs(E()-e+np.dot(new-old,S))<1e-9;U[i][x]=old
    C=[]
    for it in range(burn+sweeps):
        for i in range(4):
            for color in (0,1):
                m=par==color;S=staple(U,i)[m];r=np.linalg.norm(S,axis=1);n=S/np.maximum(r,1e-300)[:,None];n[r==0]=[1,0,0,0];U[i][m]=mul(n,draw(rng,beta*r))
        if it>=burn:
            M=sum((1-plaq(U,i,j)).mean(axis=(1,2,3)) for i in range(1,4) for j in range(i+1,4))/3
            C.append(np.fft.irfft(abs(np.fft.rfft(M))**2,n=T)/T)
    C=np.array(C);D=C-2*np.roll(C,-1,axis=1)+np.roll(C,-2,axis=1);F=np.roll(D,1,axis=1)-2*D+np.roll(D,-1,axis=1);Q=.04*D-.8*F
    rows=[]
    for t in (1,2,T//4):
        row={'t':t}
        for name,X in [('D2',D),('E4',F),('Q',Q)]:
            b=X[:,t].reshape(8,-1).mean(1);row[name]=float(b.mean());row[name+'_batch_se']=float(b.std(ddof=1)/np.sqrt(8))
        rows.append(row)
    return dict(T=T,L=L,beta=beta,seed=seed,burn=burn,sweeps=sweeps,rows=rows)
def controls():
    rows=[]
    for p in (32,64,128,256,512,1024):
        t=p//4
        for name in ('gapped','gapless'):
            if name=='gapped':C=lambda u:(math.exp(-u)+math.exp(-(p-u)))/(1-math.exp(-p))
            else:C=lambda u:sum(abs(u+j*p)**-8 for j in range(-20,21))
            D=lambda u:C(u)-2*C(u+1)+C(u+2)
            d=D(t);f=D(t-1)-2*d+D(t+1);rows.append(dict(p=p,kind=name,D2=d,E4_over_D2=f/d,Q_over_D2=.04-.8*f/d))
    assert all(r['Q_over_D2']<0 for r in rows if r['kind']=='gapped');assert rows[-1]['Q_over_D2']>0
    return rows
if __name__=='__main__':
    print(json.dumps({'controls':controls()}),flush=True)
    for T,beta,seed in [(16,2.3,369),(32,2.3,370),(32,2.6,371)]:print(json.dumps(run(T,beta,seed)),flush=True)
