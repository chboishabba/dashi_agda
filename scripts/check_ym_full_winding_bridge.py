"""Actual SU(2) Wilson two-topology pressure: exact seam-link marginal + bridge.
Finite MCMC diagnostic; no mixing, continuum or gap certification.
"""
import argparse
import json
from fractions import Fraction as F
from time import monotonic
import numpy as np
from scipy.special import ive, expit
from scipy.optimize import brentq


def mul(a,b):
    x,y=a[...,0],b[...,0]; u,v=a[...,1:],b[...,1:]
    return np.concatenate(((x*y-(u*v).sum(-1))[...,None],x[...,None]*v+y[...,None]*u+np.cross(u,v)),axis=-1)


def conj(a):
    return a*np.array([1.,-1.,-1.,-1.])


def draw(rng,k):
    z=np.empty(len(k)); ids=np.arange(len(k))
    while len(ids):
        kk=k[ids]; small=kk<1; y=np.empty(len(ids)); acc=np.zeros(len(ids),bool)
        if small.any():
            a=rng.normal(size=(small.sum(),4)); a/=np.linalg.norm(a,axis=1)[:,None]
            y[small]=1-a[:,0]; acc[small]=rng.random(small.sum())<np.exp(-kk[small]*y[small])
        if (~small).any():
            b=rng.gamma(1.5,1/kk[~small]); y[~small]=b
            acc[~small]=rng.random(len(b))<np.sqrt(np.maximum(0,1-b/2))
        z[ids[acc]]=1-y[acc]; ids=ids[~acc]
    a=rng.normal(size=(len(k),3)); a/=np.linalg.norm(a,axis=1)[:,None]
    return np.column_stack((z,a*np.sqrt(np.maximum(0,1-z*z))[:,None]))


def logz(k):
    k=np.asarray(k,dtype=float); out=np.empty_like(k); m=k>1e-5
    out[m]=k[m]+np.log(2*ive(1,k[m])/k[m]); out[~m]=np.log1p(k[~m]**2/8+k[~m]**4/192)
    return out


class Geometry:
    def __init__(self,T):
        L=2*T; shape=(2,T,L,L,L); self.T=T; self.L=L
        n=np.prod(shape); sites=np.arange(n).reshape(shape)
        coords=np.indices(shape)
        self.n=4*n; self.shape=shape
        self.tables=[]; self.faces=[]
        for bit in (0,1):
            shifts=[]
            for i in range(4):
                a=np.roll(sites,-1,axis=i+1)
                if i==0 and bit: a[:,-1]=a[::-1,-1].copy()
                shifts.append(a.reshape(-1))
            face=[]; base=sites.reshape(-1)
            for i in range(4):
                for j in range(i+1,4):
                    face.append(np.column_stack((i*n+base,j*n+shifts[i],i*n+shifts[j],j*n+base)))
            face=np.concatenate(face); self.faces.append(face)
            tab=np.empty((4*n,6,3),dtype=int); sign=np.empty((4*n,6,3),dtype=bool); flip=np.empty((4*n,6),dtype=bool)
            count=np.zeros(4*n,dtype=int); signs=np.array([False,False,True,True])
            for k in range(4):
                idx=face[:,k]; rest=[(k+j)%4 for j in (1,2,3)]
                # Each link appears many times in this slot: stable sort then fill ranks.
                order=np.argsort(idx,kind='stable'); ii=idx[order]; ranks=np.arange(len(ii))-np.maximum.accumulate(np.where(np.r_[True,ii[1:]!=ii[:-1]],np.arange(len(ii)),0))
                ranks+=count[ii]
                tab[ii,ranks]=face[order][:,rest]; sign[ii,ranks]=signs[rest]; flip[ii,ranks]=not signs[k]
                count+=np.bincount(idx,minlength=4*n)
            assert np.all(count==6)
            self.tables.append((tab,sign,flip))
        colors=(coords[1:]).sum(0)%(2 if T%2==0 else 3)
        self.groups=[i*n+sites[colors==c] for i in range(4) for c in np.unique(colors)]
        self.selected=sites[(coords[1]==T-1)&((coords[2]+coords[3]+coords[4])%2==0)]
        changed=np.any(self.faces[0]!=self.faces[1],axis=1)
        assert changed.sum()==6*L**3
        for face in self.faces:
            assert np.all(np.isin(face[changed],self.selected).sum(1)==1)
            assert np.all(np.isin(face[~changed],self.selected).sum(1)==0) # selected temporal links only seam faces
            for ix in self.groups: assert np.all(np.isin(face,ix).sum(1)<=1)

        # Post-marginal interpolation has a larger dependency graph than
        # the raw plaquettes: links in one generated Bessel factor conflict.
        deps=[set() for _ in range(self.n)]
        for tab,_,_ in self.tables:
            for e in self.selected:
                for link in np.unique(tab[e]): deps[link].add(int(e))
        self.corrected_groups=[]
        for ix in self.groups:
            bins=[]
            for link in ix:
                for row,used in bins:
                    if not (used & deps[link]):
                        row.append(link); used.update(deps[link]); break
                else: bins.append(([link],set(deps[link])))
            for row,used in bins:
                affected=[]; owner=[]
                for j,link in enumerate(row):
                    for e in sorted(deps[link]): affected.append(e); owner.append(j)
                assert len(affected)==len(set(affected))==len(used)
                self.corrected_groups.append((np.array(row),np.array(affected,dtype=int),np.array(owner,dtype=int)))

    def staple(self,U,ix,bit):
        tab,sign,flip=self.tables[bit]; a=U[tab[ix]].copy()
        a[...,1:]*=np.where(sign[ix],-1.,1.)[...,None]
        s=mul(mul(a[:,:,0],a[:,:,1]),a[:,:,2]); s[...,1:]*=np.where(flip[ix],-1.,1.)[...,None]
        return s.sum(1)

    def trace_sum(self,U,bit):
        a=U[self.faces[bit]]
        return mul(mul(mul(a[:,0],a[:,1]),conj(a[:,2])),conj(a[:,3]))[:,0].sum()

    def seam(self,U,beta,grid,post=False):
        A=self.staple(U,self.selected,0); B=self.staple(U,self.selected,1)
        S=A[None]+grid[:,None,None]*(B-A)[None]
        r=np.linalg.norm(S,axis=-1); k=beta*r
        val=logz(k).sum(1)
        if post: val=(1-grid)*val[0]+grid*val[-1]
        return val-val[0]

    def correction(self,U,beta,s,ix):
        A=self.staple(U,ix,0); B=self.staple(U,ix,1)
        return (1-s)*logz(beta*np.linalg.norm(A,axis=1))+s*logz(beta*np.linalg.norm(B,axis=1))-logz(beta*np.linalg.norm((1-s)*A+s*B,axis=1))

    def sweep(self,U,beta,s,rng,post=False):
        groups=self.corrected_groups if post and 0<s<1 else [(ix,None,None) for ix in self.groups]
        accepted=proposed=0
        for ix,affected,owner in groups:
            a=self.staple(U,ix,0)
            if s: a=(1-s)*a+s*self.staple(U,ix,1)
            r=np.linalg.norm(a,axis=1); n=a/np.maximum(r,1e-300)[:,None]; n[r==0]=[1,0,0,0]
            if affected is not None and len(affected):
                old=U[ix].copy(); corr=self.correction(U,beta,s,affected)
                U[ix]=mul(n,draw(rng,beta*r))
                delta=np.bincount(owner,weights=self.correction(U,beta,s,affected)-corr,minlength=len(ix))
                ok=np.log(rng.random(len(ix)))<=delta
                U[ix[~ok]]=old[~ok]
                touched=np.bincount(owner,minlength=len(ix))>0
                accepted+=int(ok[touched].sum()); proposed+=int(touched.sum())
            else: U[ix]=mul(n,draw(rng,beta*r))
        return accepted,proposed


def validate(g):
    rng=np.random.default_rng(408); U=rng.normal(size=(g.n,4)); U/=np.linalg.norm(U,axis=1)[:,None]
    checks=0
    for bit in (0,1):
        base=g.trace_sum(U,bit)
        for i in rng.choice(g.n,24,replace=False):
            old=U[i].copy(); s=g.staple(U,np.array([i]),bit)[0]
            new=rng.normal(size=4); new/=np.linalg.norm(new); U[i]=new
            assert abs(g.trace_sum(U,bit)-base-(new-old)@s)<1e-9
            U[i]=old; checks+=1
    # Seam relative weights are invariant under arbitrary changes of eliminated links.
    grid=np.array([0.,.2,.5,.8,1.]); a=g.seam(U,2.3,grid)
    U[g.selected]=rng.normal(size=(len(g.selected),4)); U[g.selected]/=np.linalg.norm(U[g.selected],axis=1)[:,None]
    assert np.max(np.abs(a-g.seam(U,2.3,grid)))<1e-10; checks+=1
    # Exact finite bridge identity (two positive measures on one retained carrier).
    for n in range(2,9):
        for j in range(8):
            a=list(map(int,rng.integers(1,20,n))); b=list(map(int,rng.integers(1,20,n)))
            v=sum(F(x*y,x+y) for x,y in zip(a,b))
            assert (v/sum(a))/(v/sum(b))==F(sum(b),sum(a)); checks+=1
    # Check all generated-factor dependency colour classes against complete
    # correction changes on one random simultaneous update per class.
    for ix,affected,owner in g.corrected_groups:
        if not len(affected): continue
        before=g.correction(U,2.3,.4,g.selected).sum()
        part=g.correction(U,2.3,.4,affected)
        V=U.copy(); V[ix]=rng.normal(size=(len(ix),4)); V[ix]/=np.linalg.norm(V[ix],axis=1)[:,None]
        after=g.correction(V,2.3,.4,g.selected).sum()
        assert abs(after-before-(g.correction(V,2.3,.4,affected)-part).sum())<1e-9
        checks+=1
    # A flat literal centre-gauge fixture: endpoint weights equal, but the
    # raw midpoint interpolates opposite staples and pays an artificial cost.
    U=np.zeros((4,*g.shape,4)); U[...,0]=1
    U[1:,1,0,...,0]=-1
    spatial=np.indices((g.L,)*3).sum(0)%2==0
    U[0,1,0,...,0][spatial]=-1
    U=U.reshape(-1,4)
    A=g.staple(U,g.selected,0); B=g.staple(U,g.selected,1)
    assert np.array_equal(A,-B) and np.all(np.linalg.norm(A,axis=1)==6)
    for bit,S in enumerate((A,B)):
        V=U.copy(); V[g.selected]=S/6
        assert g.trace_sum(V,bit)==len(g.faces[bit])
        checks+=1
    for beta in (.35,2.3,8.):
        raw=g.seam(U,beta,np.array([0.,.5,1.]))
        post=g.seam(U,beta,np.array([0.,.5,1.]),True)
        assert np.max(abs(post))<1e-10 and abs(raw[1]+len(g.selected)*float(logz(np.array(6*beta))))<1e-8
        assert abs(g.correction(U,beta,.5,g.selected).sum()+raw[1])<1e-8
        checks+=2
    # Cleared harmonic-overlap chord and detailed-balance correction.
    for l in (F(1,8),F(1,2),F(1)):
        for u in (F(1),F(2),F(8)):
            for j in range(9):
                r=l+(u-l)*j/8
                assert r*(1+l)*(1+u)-(r+l*u)*(1+r)==(r-l)*(u-r)
                checks+=1
    for a in range(1,9):
        for b in range(1,9):
            assert a*min(F(1),F(b,a))==b*min(F(1),F(a,b))
            checks+=1
    return checks


def bridge(samples):
    # exact population bridge identity; empirical ratios only
    p=[]; overlap=[]
    for i in range(len(samples)-1):
        d0=samples[i][:,i+1]-samples[i][:,i]; d1=samples[i+1][:,i+1]-samples[i+1][:,i]
        def residual(ell): return expit(d0-ell).mean()-expit(ell-d1).mean()
        ell=brentq(residual,min(d0.min(),d1.min())-50,max(d0.max(),d1.max())+50)
        p.append(float(ell)); overlap.append(float(expit(d0-ell).mean()))
    return -sum(p),p,overlap


def run(g,beta,nodes,burn,draws,seed,reverse,post=False):
    rng=np.random.default_rng(seed); grid=np.linspace(0,1,nodes)
    U=rng.normal(size=(g.n,4)); U/=np.linalg.norm(U,axis=1)[:,None]
    result=[None]*nodes; accepted=proposed=0
    for i in (range(nodes-1,-1,-1) if reverse else range(nodes)):
        for j in range(burn):g.sweep(U,beta,grid[i],rng,post)
        rows=[]
        for j in range(draws):
            a,b=g.sweep(U,beta,grid[i],rng,post); accepted+=a; proposed+=b; rows.append(g.seam(U,beta,grid,post))
        result[i]=np.array(rows)
    psi,step,ov=bridge(result)
    # Block-to-block sensitivity, not certified standard errors.
    blocks=[bridge([a[k:k+draws//4] for a in result])[0] for k in range(0,draws,draws//4)]
    return dict(T=g.T,L=g.L,beta=beta,nodes=nodes,burn=burn,draws=draws,seed=seed,reverse=reverse,post_marginal=post,correction_acceptance=(accepted/proposed if proposed else None),psi=psi,R=float(np.tanh(psi/2)),step_log_ratios=step,min_bridge_mean=min(ov),bridge_means=ov,block_psi=blocks)


if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--T',type=int,default=3);p.add_argument('--beta',type=float,default=.35);p.add_argument('--nodes',type=int,default=9);p.add_argument('--burn',type=int,default=12);p.add_argument('--draws',type=int,default=24);p.add_argument('--seed',type=int,default=408);p.add_argument('--reverse',action='store_true');p.add_argument('--check-only',action='store_true');p.add_argument('--post',action='store_true');args=p.parse_args()
    g=Geometry(args.T); print(json.dumps(dict(T=g.T,checks=validate(g),links=int(g.n),selected=len(g.selected))),flush=True)
    if not args.check_only:
        assert args.draws%4==0
        start=monotonic(); r=run(g,args.beta,args.nodes,args.burn,args.draws,args.seed,args.reverse,args.post);r['seconds']=monotonic()-start;print(json.dumps(r),flush=True)
