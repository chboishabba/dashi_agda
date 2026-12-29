"""Original anisotropic SU2 full spatial-score Rao-Blackwell diagnostic.
Finite short independent-start chains; no certified mixing or physical gap.
"""
import argparse, json
from collections import Counter
import numpy as np
from scipy.special import ive


def mul(a,b):
    x,y=a[...,0],b[...,0];u,v=a[...,1:],b[...,1:]
    return np.concatenate(((x*y-(u*v).sum(-1))[...,None],x[...,None]*v+y[...,None]*u+np.cross(u,v)),axis=-1)
def inv(a): return a*np.array([1,-1,-1,-1])
def draw(rng,k):
    z=np.empty(len(k));ids=np.arange(len(k))
    while len(ids):
        kk=k[ids];small=kk<1;y=np.empty(len(ids));acc=np.zeros(len(ids),bool)
        if small.any():
            a=rng.normal(size=(small.sum(),4));a/=np.linalg.norm(a,axis=1)[:,None];y[small]=1-a[:,0];acc[small]=rng.random(small.sum())<np.exp(-kk[small]*y[small])
        if (~small).any():
            b=rng.gamma(1.5,1/kk[~small]);y[~small]=b;acc[~small]=rng.random(len(b))<np.sqrt(np.maximum(0,1-b/2))
        z[ids[acc]]=1-y[acc];ids=ids[~acc]
    a=rng.normal(size=(len(k),3));a/=np.linalg.norm(a,axis=1)[:,None]
    return np.column_stack((z,a*np.sqrt(np.maximum(0,1-z*z))[:,None]))
def moments(k):
    m=np.empty_like(k);p=np.empty_like(k);v=np.empty_like(k);j=k>1e-3;x=k[j]
    m[j]=ive(2,x)/ive(1,x);p[j]=m[j]/x;v[j]=1-3*p[j]-m[j]**2
    x=k[~j];m[~j]=x/4-x**3/96+x**5/1536;p[~j]=1/4-x*x/96+x**4/1536;v[~j]=1/4-x*x/32+5*x**4/1536
    return m,p,v

def filt(T):
    c=Counter();j=T//4;q=.8
    for a,b in [(j,1+q*q),(j-1,-q),(j+1,-q)]:
        for k,z in enumerate((1,-2,1)):c[(a+k)%T]+=b*z
    assert 0 not in c;return c

def Q(f,c):return sum(b*np.mean(f*np.roll(f,-d)) for d,b in c.items())

class Geo:
    def __init__(self,T,L):
        self.T=T;self.L=L;self.N=N=T*L**3;self.c=filt(T);a=np.arange(N).reshape(T,L,L,L);xyz=np.indices(a.shape);self.idx=np.empty((4*N,6,3),int);self.js=[];self.faces={};self.batches=[]
        for i in range(4):
            ap=np.roll(a,-1,axis=i).ravel();js=[j for j in range(4) if j!=i];self.js.append(js)
            for k,j in enumerate(js):
                jp=np.roll(a,-1,axis=j).ravel();jm=np.roll(a,1,axis=j).ravel();jmi=np.roll(np.roll(a,1,axis=j),-1,axis=i).ravel()
                self.idx[i*N:(i+1)*N,2*k]=np.column_stack((j*N+a.ravel(),i*N+jp,j*N+ap))
                self.idx[i*N:(i+1)*N,2*k+1]=np.column_stack((j*N+jm,i*N+jm,j*N+jmi))
                if i<j:self.faces[i,j]=np.column_stack((i*N+a.ravel(),j*N+ap,i*N+jp,j*N+a.ravel()))
            parity=sum(xyz[j] for j in js).ravel()%2
            for v in (0,1):self.batches.append((i,i*N+np.flatnonzero(parity==v)))
        for i,es in self.batches:
            assert all(np.max(np.isin(f,es).sum(1))<=1 for f in self.faces.values())
    def staples(self,u,es):
        q=u[self.idx[es]];q[...,1:]*=np.array([[1,1,-1],[-1,1,1]]*3)[None,:,:,None]
        return mul(mul(q[:,:,0],q[:,:,1]),q[:,:,2]).reshape(len(es),3,2,4).sum(2)
    def weighted(self,v,i,beta,s):return np.einsum('ejk,j->ek',v,[beta if i==0 or j==0 else s for j in self.js[i]])
    def sweep(self,u,beta,s,rng):
        for i,es in self.batches:
            b=self.weighted(self.staples(u,es),i,beta,s);k=np.linalg.norm(b,axis=1);n=b/np.maximum(k,1e-300)[:,None];n[k==0]=[1,0,0,0];u[es]=mul(n,draw(rng,k))
    def marks(self,u,beta):
        v={}
        for ij,f in self.faces.items():
            x=u[f];v[ij]=mul(mul(mul(x[:,0],x[:,1]),inv(x[:,2])),inv(x[:,3]))[:,0].reshape(self.T,-1).sum(1)
        A=v[1,2]+v[1,3]+v[2,3];F=beta*(1-(v[1,2]+v[1,3])/(2*self.L**3));return F,A
    def cond(self,u,beta,s,i,es,F,A):
        v=self.staples(u,es);b=self.weighted(v,i,beta,s);k=np.linalg.norm(b,axis=1);n=b/np.maximum(k,1e-300)[:,None];n[k==0]=[1,0,0,0];m,p,r=moments(k);mu=m[:,None]*n
        a=v[:,[j!=0 for j in self.js[i]]].sum(1);f=-beta/(2*self.L**3)*v[:,[tuple(sorted((i,j))) in ((1,2),(1,3)) for j in self.js[i]]].sum(1)
        t=(es%self.N)//self.L**3;ss=lambda x:np.bincount(t,weights=x,minlength=self.T)
        dot=lambda x,y:np.sum(x*y,axis=1)
        fm=F+ss(dot(f,mu-u[es]));am=A+ss(dot(a,mu-u[es]));cm=ss(p*dot(f,a)+(r-p)*dot(f,n)*dot(a,n))
        shape=sum(z*np.mean(cm*np.roll(fm,-d)+fm*np.roll(cm,-d)) for d,z in self.c.items())
        return Q(fm,self.c),am.sum(),shape,fm,am,cm
    def validate(self,u,beta,s,rng):
        n=0;F,A=self.marks(u,beta)
        for i,es in self.batches[2:]:
            q,a,c,f,am,cm=self.cond(u,beta,s,i,es,F,A)
            # Literal affine mark derivatives, arbitrary multi-link replacement.
            v=u.copy();v[es]=rng.normal(size=(len(es),4));v[es]/=np.linalg.norm(v[es],axis=1)[:,None];F1,A1=self.marks(v,beta)
            x=self.staples(u,es);fs=-beta/(2*self.L**3)*x[:,[tuple(sorted((i,j))) in ((1,2),(1,3)) for j in self.js[i]]].sum(1);aa=x[:,[j!=0 for j in self.js[i]]].sum(1);t=(es%self.N)//self.L**3
            for raw,coef,obs in [(F,fs,F1),(A,aa,A1)]:
                want=raw+np.bincount(t,weights=np.sum(coef*(v[es]-u[es]),axis=1),minlength=self.T);assert np.max(abs(want-obs))<1e-9;n+=1
            got=self.cond(v,beta,s,i,es,F1,A1);assert np.max(abs(got[3]-f))<1e-10 and np.max(abs(got[4]-am))<1e-9 and abs(got[2]-c)<1e-10;n+=3
            # Hold actual complement fixed, differentiate exact conditional mean of Q.
            h=1e-4;qp=self.cond(u,beta,s+h,i,es,F,A)[0];qm=self.cond(u,beta,s-h,i,es,F,A)[0]
            assert abs((qp-qm)/(2*h)-c)<2e-8;n+=1
            # Exact all-link score covariance is the derivative of each slice mark.
            fp=self.cond(u,beta,s+h,i,es,F,A)[3];fm=self.cond(u,beta,s-h,i,es,F,A)[3]
            assert np.max(abs((fp-fm)/(2*h)-cm))<2e-8;n+=1
        return n

def run(T,L,beta,s,burn,obs,seed):
    g=Geo(T,L);rngs=[np.random.default_rng(seed+r) for r in range(3)];us=[];checks=0
    for rng in rngs:
        u=rng.normal(size=(4*g.N,4));u/=np.linalg.norm(u,axis=1)[:,None];checks+=g.validate(u,beta,s,rng)
        for _ in range(burn):g.sweep(u,beta,s,rng)
        us.append(u)
    rows=[]
    for k in range(obs):
        raw=[];cond=[]
        for u,rng in zip(us,rngs):
            g.sweep(u,beta,s,rng);F,A=g.marks(u,beta);raw.append([Q(F,g.c),A.sum()]);cond.append([g.cond(u,beta,s,i,es,F,A)[:3] for i,es in g.batches[2:]])
        raw=np.array(raw);cond=np.array(cond);contrast=lambda x:x-(x.sum(axis=0)-x)/2
        qr,ar=raw.T;qc,ac,sh=cond.transpose(2,0,1);outer=np.mean(qc*contrast(ac));shape=sh.mean();rows.append([qr.mean(),qc.mean(),np.mean(qr*contrast(ar)),outer,shape,outer+shape])
    rows=np.array(rows);mean=rows.mean(0);var=rows.var(0,ddof=1);blocks=np.array_split(rows,8);scatter=np.std([b.mean(0) for b in blocks],axis=0,ddof=1)/np.sqrt(8)
    return dict(T=T,L=L,beta=beta,s=s,burn=burn,triples=obs,checks=checks,columns=['Qraw','Qconditional','raw_slope','neutral_outer','shape','full_RB_slope'],mean=mean.tolist(),sample_var=var.tolist(),eight_block_scatter=scatter.tolist(),variance_reduction=1-var[-1]/var[2])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--T',type=int,default=16);p.add_argument('--L',type=int,default=4);p.add_argument('--beta',type=float,default=2.3);p.add_argument('--s',type=float,default=2.3);p.add_argument('--burn',type=int,default=48);p.add_argument('--obs',type=int,default=64);p.add_argument('--seed',type=int,default=369);a=p.parse_args();print(json.dumps(run(a.T,a.L,a.beta,a.s,a.burn,a.obs,a.seed)),flush=True)
