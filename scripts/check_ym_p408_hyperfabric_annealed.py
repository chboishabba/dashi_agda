"""Direct finite SU(2) tilted Wilson sampler and full C3 orbit estimator.
No importance reweighting between couplings. Finite exploratory chains, not mixing/gap certification.
"""
import argparse, itertools as it, json, time
from collections import Counter
import numpy as np
from scipy.special import ive


def mul(a,b):
    x,y=a[...,0],b[...,0];u,v=a[...,1:],b[...,1:]
    return np.concatenate(((x*y-(u*v).sum(-1))[...,None],x[...,None]*v+y[...,None]*u+np.cross(u,v)),axis=-1)
def inv(a):return a*np.array([1,-1,-1,-1])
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
def logscaled(x):
    x=np.asarray(x);z=np.empty_like(x);m=x>1e-5
    z[m]=np.log(2*ive(1,x[m])/x[m]);z[~m]=np.log1p(x[~m]**2/8+x[~m]**4/192)-x[~m];return z
def score(beta,r):return logscaled(np.asarray(6.*beta))-logscaled(beta*r)
def meanratio(x):
    z=np.empty_like(x);m=x>1e-5;z[m]=ive(2,x[m])/ive(1,x[m]);z[~m]=x[~m]/4-x[~m]**3/96;return z

def coeff(T):
    j=max(2,T//4);q=.8;d=Counter()
    for a,b in [(j,1+q*q),(j-1,-q),(j+1,-q)]:
        for k,z in enumerate((1,-2,1)):d[(a+k)%T]+=b*z
    assert 0 not in d
    return d

def filtered(m):return sum(c*np.mean(m*np.roll(m,-d,axis=-1),axis=-1) for d,c in coeff(m.shape[-1]).items())

class Geometry:
    def __init__(self,T,L):
        self.shape=(T,L,L,L);self.N=N=int(np.prod(self.shape));self.T=T;self.L=L
        a=np.arange(N).reshape(self.shape);coords=np.indices(self.shape);self.mask=((coords[0]+coords[2]+coords[3])%2==0).ravel();self.selected=N+np.flatnonzero(self.mask)
        self.idx=np.empty((4*N,6,3),int);self.sign=np.array([[1,1,-1],[-1,1,1]]*3)
        faces=[];markfaces=[]
        for i in range(4):
            ap=np.roll(a,-1,axis=i).ravel()
            for k,j in enumerate(x for x in range(4) if x!=i):
                jp=np.roll(a,-1,axis=j).ravel();jm=np.roll(a,1,axis=j).ravel();jmi=np.roll(np.roll(a,1,axis=j),-1,axis=i).ravel();
                self.idx[i*N:(i+1)*N,2*k]=np.column_stack((j*N+a.ravel(),i*N+jp,j*N+ap))
                self.idx[i*N:(i+1)*N,2*k+1]=np.column_stack((j*N+jm,i*N+jm,j*N+jmi))
                if i<j:
                    ff=np.column_stack((i*N+a.ravel(),j*N+ap,i*N+jp,j*N+a.ravel()));faces.extend(ff)
                    if i==1 and j in (2,3):markfaces.extend(ff)
        self.faces=np.asarray(faces);self.markfaces=np.asarray(markfaces);self.mark_affected=[[] for _ in range(4*N)]
        for p,f in enumerate(self.markfaces):
            for e in set(f):self.mark_affected[e].append(p)
        assert np.max(np.isin(self.faces,self.selected).sum(1))<=1
        affected=[set() for _ in range(4*N)];conf=[set() for _ in range(4*N)]
        for x in self.faces:
            for e in x:conf[e].update(int(f) for f in x if f!=e)
        for e in self.selected:
            v=set(self.idx[e].ravel());assert not v.intersection(self.selected)
            for j in v:affected[j].add(int(e));conf[j].update(int(k) for k in v if k!=j)
        self.affected=affected;self.batches=[]
        for i in range(4):
            colors={}
            for e in range(i*N,(i+1)*N):
                used={colors[j] for j in conf[e] if j in colors};k=0
                while k in used:k+=1
                colors[e]=k
            for k in range(max(colors.values())+1):
                es=np.array([e for e,v in colors.items() if v==k]);ls=[sorted(affected[e]) for e in es];flat=np.array(list(it.chain.from_iterable(ls)),int);owners=np.repeat(np.arange(len(es)),[len(x) for x in ls]);
                assert len(flat)==len(set(flat));assert all(not conf[e].intersection(es) for e in es)
                self.batches.append((es,flat,owners))
        self.refined_batches=[max((b for b in self.batches if b[0][0]//N==i and len(b[1])>0),key=lambda b:len(b[0])) for i in (1,2,3)]
    def staples(self,u,es):
        q=u[self.idx[es]];q[...,1:]*=self.sign[None,:,:,None];return mul(mul(q[:,:,0],q[:,:,1]),q[:,:,2]).sum(1)
    def scores(self,u,es,beta):
        r=np.linalg.norm(self.staples(u,es),axis=-1);return score(beta,r),r
    def energy(self,u):
        x=u[self.faces];return (1-mul(mul(mul(x[:,0],x[:,1]),inv(x[:,2])),inv(x[:,3]))[:,0]).sum()
    def sweep(self,u,beta,v,rng,check=False):
        ac=tot=0
        for es,flat,owners in self.batches:
            old=u[es].copy();S=self.staples(u,es);r=np.linalg.norm(S,axis=-1);n=S/np.maximum(r,1e-300)[:,None];n[r==0]=[1,0,0,0]
            R0=self.scores(u,flat,beta)[0] if len(flat) else np.empty(0)
            if check:E0=self.energy(u);F0=self.scores(u,self.selected,beta)[0].sum()
            new=mul(n,draw(rng,beta*r));u[es]=new
            if len(flat):
                delta=np.bincount(owners,weights=self.scores(u,flat,beta)[0]-R0,minlength=len(es))
            else:delta=np.zeros(len(es))
            if check:
                assert abs(self.energy(u)-E0+np.sum((new-old)*S))<1e-8
                assert abs(self.scores(u,self.selected,beta)[0].sum()-F0-delta.sum())<1e-8
            ok=np.log(rng.random(len(es)))<np.minimum(0,v*delta);u[es[~ok]]=old[~ok]
            if check:assert abs(self.scores(u,self.selected,beta)[0].sum()-F0-delta[ok].sum())<1e-8
            ac+=int(ok.sum());tot+=len(es)
        return ac/tot
    def raw(self,u,beta):
        U=u.reshape(4,*self.shape,4);m=mark(U,beta);r,rr=self.scores(u,self.selected,beta);reg=r[rr>=3].sum();return float(filtered(m)),float(reg),float(r.sum()-reg),float(np.mean(rr>=3))
    def conditional(self,u,beta):
        V=u.copy();S=self.staples(u,self.selected);r=np.linalg.norm(S,axis=-1);V[self.selected]=S*(meanratio(beta*r)/np.maximum(r,1e-300))[:,None];return float(filtered(mark(V.reshape(4,*self.shape,4),beta)))

    def split(self,u,es,beta):
        r,rr=self.scores(u,es,beta);reg=r*(rr>=3);return np.stack((reg,r-reg),axis=-1)
    def face_values(self,u,ids):
        x=u[self.markfaces[ids]];return 1-mul(mul(mul(x[:,0],x[:,1]),inv(x[:,2])),inv(x[:,3]))[:,0]
    def spatial_orbit(self,U,beta,v,batch,brute=False):
        # Haar-preserving relative coordinates at fixed complement; not a global gauge fixing.
        es,fs,owners=batch;E=len(es);T=self.T
        times=(es%self.N)//self.L**3;ml=[self.mark_affected[e] for e in es];ms=np.array(list(it.chain.from_iterable(ml)),int);mo=np.repeat(np.arange(E),[len(x) for x in ml]);assert len(ms)==len(set(ms))
        n=[];r=[];z=[];m0=[];s0=[];baseF=[];baseR=[]
        for u in U:
            a=self.staples(u,es);rr=np.linalg.norm(a,axis=-1);a=a/np.maximum(rr,1e-300)[:,None];a[rr==0]=[1,0,0,0];n.append(a);r.append(rr);z.append(mul(inv(a),u[es]));m0.append(self.face_values(u,ms));s0.append(self.split(u,fs,beta));baseF.append(mark(u.reshape(4,*self.shape,4),beta));baseR.append(self.split(u,self.selected,beta).sum(0))
        n,r,z,m0,s0,F,R=map(np.array,(n,r,z,m0,s0,baseF,baseR));df=np.zeros((E,3,3));dr=np.zeros((E,3,3,2));lw=np.zeros((E,3))
        for k in (1,2):
            zz=np.roll(z,-k,axis=0);lw[:,k]=beta*(r*(zz[:,:,0]-z[:,:,0])).sum(0)
            for j,u in enumerate(U):
                uu=u.copy();uu[es]=mul(n[j],zz[j]);df[:,k,j]=np.bincount(mo,weights=self.face_values(uu,ms)-m0[j],minlength=E)*beta/(2*self.L**3)
                ss=self.split(uu,fs,beta)-s0[j]
                for l in range(2):dr[:,k,j,l]=np.bincount(owners,weights=ss[:,l],minlength=E)
                if brute:
                    assert abs(self.energy(uu)-self.energy(u)+np.sum(r[j]*(zz[j,:,0]-z[j,:,0])))<1e-8
                    assert np.max(abs(self.split(uu,self.selected,beta).sum(0)-R[j]-dr[:,k,j].sum(0)))<1e-8
                    assert np.max(abs(mark(uu.reshape(4,*self.shape,4),beta)-F[j]-np.bincount(times,weights=df[:,k,j],minlength=T)))<1e-8
            lw[:,k]+=v*dr[:,k].sum(axis=(1,2))
        p=np.exp(lw-lw.max(axis=1,keepdims=True));p/=p.sum(axis=1,keepdims=True)
        D=1.5*R-.5*R.sum(axis=0);dd=1.5*dr-.5*dr.sum(axis=2,keepdims=True)
        mf=np.einsum('ek,ekr->er',p,df);md=np.einsum('ek,ekrl->erl',p,dd);cv=np.einsum('ek,ekr,ekrl->erl',p,df-mf[:,None],dd-md[:,None]);D+=md.sum(axis=0)
        C=np.zeros((3,T,2))
        for j in range(3):
            F[j]+=np.bincount(times,weights=mf[:,j],minlength=T)
            for l in range(2):C[j,:,l]=np.bincount(times,weights=cv[:,j,l],minlength=T)
        q=filtered(F);a=(q[:,None]*D).mean(0)
        for d,b in coeff(T).items():a+=b*(C*np.roll(F,-d,axis=1)[:,:,None]+F[:,:,None]*np.roll(C,-d,axis=1)).mean(axis=(0,1))
        got=np.r_[q.mean(),a]
        if brute:
            assert E<=4;want=np.zeros(3)
            # Reconstruct base marks/scores and enumerate every independent phase assignment.
            for phase in it.product(range(3),repeat=E):
                ix=(np.arange(E),np.array(phase));f=np.array(baseF).copy();d=1.5*np.array(baseR)-.5*np.sum(baseR,axis=0)
                for j in range(3):f[j]+=np.bincount(times,weights=df[ix][:,j],minlength=T)
                d+=dd[ix].sum(0);qq=filtered(f);want+=p[ix].prod()*np.r_[qq.mean(),(qq[:,None]*d).mean(0)]
            assert np.max(abs(want-got))<1e-9,(want,got)
        return got,float(np.mean(1-p.max(axis=1)))

def sh(x,j,k=1):return np.roll(x,-k,axis=j+1) # array replica,time,x,y,z,quaternion

def mark(U,beta):
    # U direction,time,x,y,z,quat; optionally an extra replica axis after direction.
    a=U[1];triple=a.ndim==6;off=int(triple)
    p=lambda j:mul(mul(mul(a,np.roll(U[j],-1,axis=1+off)),inv(np.roll(a,-1,axis=j+off))),inv(U[j]))[...,0]
    return beta*(1-(p(2)+p(3))/2).mean(axis=tuple(range(1+off,4+off)))

def tables(U,beta,mask):
    # U direction,replica,time,x,y,z,quat; phase at current slice fixed to 0.
    _,_,T,L,_,_,_=U.shape;w=np.zeros((T,3));a=U[0]
    for j in (1,2,3):
        p=mul(mul(inv(a),U[j]),sh(a,j));b=sh(U[j],0)
        for e in range(3):w[:,e]+=beta*(p*np.roll(b,-e,axis=0)).sum(axis=(0,2,3,4,5))
    w-=w.max(axis=1,keepdims=True)
    a=U[1];S=np.zeros_like(a)
    for j in (2,3):
        b=U[j];S+=mul(mul(b,sh(a,j)),inv(sh(b,1)))+sh(mul(mul(inv(b),a),sh(b,1)),j,-1)
    b=U[0];f=sh(a,0);back=sh(mul(mul(inv(b),a),sh(b,1)),0,-1)
    R=np.zeros((T,3,3,3,2));mask=mask.reshape(T,L,L,L)
    for d,e in it.product(range(3),repeat=2):
        r=np.linalg.norm(S+mul(mul(b,np.roll(f,-e,axis=0)),inv(sh(b,1)))+np.roll(back,d,axis=0),axis=-1);z=score(beta,r)*mask[None];reg=z*(r>=3)
        R[:,d,e,:,0]=reg.sum(axis=(2,3,4)).T;R[:,d,e,:,1]=(z-reg).sum(axis=(2,3,4)).T
    return w,R,mark(U,beta)

def orbit(w,R,F,v):
    # Positive 9-state label/increment transfer; signed source insertion (R0-(R1+R2)/2).
    T=len(w);K=np.zeros((T,9,9));J=np.zeros((2,T,9,9));A=np.zeros((T,9,9));V=R.sum(axis=(3,4));log=w[:,None,:]+v*V;log-=log.max(axis=(1,2),keepdims=True)
    for l,d,e in it.product(range(3),repeat=3):
        x=3*l+d;y=3*((l+e)%3)+e;k=np.exp(log[:,d,e]);K[:,x,y]=k
        J[:,:,x,y]=(k[:,None]*(1.5*R[:,d,e,l,:]-.5*R[:,d,e].sum(axis=1))).T
    for l in range(3):A[:,3*l:3*l+3,3*l:3*l+3]=F[l,:,None,None]*np.eye(3)
    # Segment products and their two signed-source derivatives. Global scales cancel.
    P=np.empty((T,T+1,9,9));D=np.empty((2,T,T+1,9,9));P[:,0]=np.eye(9);D[:,:,0]=0
    for n in range(1,T+1):
        k=K[(np.arange(T)+n-1)%T];j=J[:,(np.arange(T)+n-1)%T];P[:,n]=P[:,n-1]@k;D[:,:,n]=D[:,:,n-1]@k+P[None,:,n-1]@j
    den=np.trace(P[0,T]);assert den>0
    val=0.;cov=np.zeros(2)
    for d,c in coeff(T).items():
        u=(np.arange(T)+d)%T;L=A@P[:,d];B=A[u]@P[u,T-d];val+=c*np.trace(L@B,axis1=-2,axis2=-1).mean()/den
        E=A[None]@D[:,:,d];G=A[u][None]@D[:,u,T-d];cov+=c*np.trace(E@B[None]+L[None]@G,axis1=-2,axis2=-1).mean(axis=-1)/den
    return np.r_[val,cov]

def validate():
    rng=np.random.default_rng(369);g=Geometry(6,2);u=rng.normal(size=(3,4*g.N,4));u/=np.linalg.norm(u,axis=-1,keepdims=True)
    for x in u:g.sweep(x,2.3,.5,rng,True)
    U=u.reshape(3,4,*g.shape,4).transpose(1,0,2,3,4,5,6);w,R,F=tables(U,2.3,g.mask);rows=[];checks=0
    for ell0 in it.product(range(3),repeat=5):
        ell=np.array((0,*ell0));d=(np.roll(ell,-1)-ell)%3;idx=(np.arange(6),np.roll(d,1),d);r=R[idx];r=np.array([np.roll(r[s],-ell[s],axis=0) for s in range(6)]).sum(0);f=np.array([np.roll(F[:,s],-ell[s]) for s in range(6)]).T;q=filtered(f);z=q.mean();cov=.5*((q-q.mean())[:,None]*(r-r.mean(0))).sum(0);rows.append((w[np.arange(6),d].sum(),r.sum(),np.r_[z,cov]));
        if checks<8:
            shifted=np.stack([np.roll(U[:,:,s],-ell[s],axis=1) for s in range(6)],axis=2).transpose(1,0,2,3,4,5,6).reshape(3,4*g.N,4)
            raw=np.array([g.raw(x,2.3)[:3] for x in shifted]);assert np.max(abs(raw[:,0]-q))<1e-10;assert np.max(abs(raw[:,1:]-r))<1e-10
            # All three-copy original energy differences must match seam weight ratios.
            diff=sum(g.energy(x) for x in shifted)-sum(g.energy(x) for x in u)
            assert abs(-2.3*diff-(w[np.arange(6),d].sum()-w[:,0].sum()))<1e-8;checks+=1
    for v in (0,.5,1):
        log=np.array([a+v*b for a,b,_ in rows]);p=np.exp(log-log.max());p/=p.sum();want=p@np.array([x[2] for x in rows]);got=orbit(w,R,F,v);assert np.max(abs(got-want))<1e-9,(got,want)
    for b in g.refined_batches:
        es=b[0][:3];ls=[sorted(g.affected[e]) for e in es];fs=np.array(list(it.chain.from_iterable(ls)),int);owners=np.repeat(np.arange(len(es)),[len(x) for x in ls]);g.spatial_orbit(u,2.3,.5,(es,fs,owners),True)
    # Exact source-score derivative by conditional expectation comparison on finite orbit.
    print('PASS',checks,'direct raw phase-action/score comparisons, 3 complete orbit sums, 3 refined private orbit enumerations, all coloured batch identities',flush=True)

def run(T,L,beta,burn,obs,seed,tilts):
    g=Geometry(T,L);print('geometry',T,L,'colour batches',len(g.batches),flush=True)
    output=[]
    for v in tilts:
        rng=[np.random.default_rng(seed+100*int(2*v)+i) for i in range(3)];U=[r.normal(size=(4*g.N,4)) for r in rng]
        for u in U:u/=np.linalg.norm(u,axis=-1,keepdims=True)
        acc=[];raw=[];conditional=[];rb=[];spatial=[];mix=[]
        for n in range(burn+obs):
            aa=[g.sweep(u,beta,v,r) for u,r in zip(U,rng)]
            if n>=burn:
                acc+=aa;row=np.array([g.raw(u,beta) for u in U]);raw.append(row);conditional.append([g.conditional(u,beta) for u in U]);W=np.stack(U).reshape(3,4,*g.shape,4).transpose(1,0,2,3,4,5,6);rb.append(orbit(*tables(W,beta,g.mask),v));sp=[g.spatial_orbit(U,beta,v,b) for b in g.refined_batches];spatial.append(np.mean([a[0] for a in sp],axis=0));mix.append(np.mean([a[1] for a in sp]))
        raw=np.array(raw);rb=np.array(rb);spatial=np.array(spatial);cond=np.array(conditional);x=raw[:,:,:3].reshape(-1,3);q=cond.ravel();r=x[:,1:];direct=.5*np.sum((raw[:,:,0]-raw[:,:,0].mean(axis=1,keepdims=True))[:,:,None]*(raw[:,:,1:3]-raw[:,:,1:3].mean(axis=1,keepdims=True)),axis=1)
        d=np.r_[raw[:,:,0].mean(),direct.mean(0)];rbmean=rb.mean(0);cov=((q-q.mean())[:,None]*(r-r.mean(0))).mean(0)
        # Descriptive batch variation, not a certified mixing-based SE.
        b=rb[:obs//4*4].reshape(4,-1,3).mean(1);o=dict(v=v,acceptance=float(np.mean(acc)),regular_fraction=float(raw[:,:,3].mean()),conditional_Q=float(q.mean()),conditional_pooled_cov=cov.tolist(),raw_replica=d.tolist(),orbit=rbmean.tolist(),orbit_sd=rb.std(0,ddof=1).tolist(),spatial_orbit=spatial.mean(0).tolist(),spatial_orbit_sd=spatial.std(0,ddof=1).tolist(),private_phase_nonmodal_mass=float(np.mean(mix)),raw_replica_sd=np.column_stack((raw[:,:,0].mean(1),direct)).std(0,ddof=1).tolist(),orbit_batch_sd=b.std(0,ddof=1).tolist(),chain_conditional_Q=cond.mean(0).tolist());output.append(o);print(json.dumps(o),flush=True)
    print(json.dumps(dict(T=T,L=L,beta=beta,burn=burn,observations_per_chain=obs,seed=seed,results=output)),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--T',type=int,default=16);p.add_argument('--L',type=int,default=4);p.add_argument('--beta',type=float,default=2.3);p.add_argument('--burn',type=int,default=24);p.add_argument('--obs',type=int,default=24);p.add_argument('--seed',type=int,default=369);p.add_argument('--tilt',type=float,nargs='+',default=[0,.5,1]);p.add_argument('--validate-only',action='store_true');a=p.parse_args();validate()
    if not a.validate_only:run(a.T,a.L,a.beta,a.burn,a.obs,a.seed,a.tilt)
