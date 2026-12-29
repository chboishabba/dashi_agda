"""Full periodic 4D SU(2) Wilson signed score / directional Ward check.

Time axis 0; unit quaternion S^3 Haar metric (Casimir l(l+2)).
No independence of plaquettes or replacement of the Wilson action.
Finite exact incidence/force tests; optional non-certified heatbath diagnostics.
The diagnostic is NOT a continuum/physical mass-gap certificate.
"""
import argparse
import json
import math
from fractions import Fraction
from itertools import combinations, product
import numpy as np


def mul(a,b):
    w,x,y,z=np.moveaxis(a,-1,0); t,u,v,r=np.moveaxis(b,-1,0)
    return np.stack((w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,
                     w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t),axis=-1)


def inv(a):
    return a*np.array([1,-1,-1,-1])


def unit(rng,shape):
    q=rng.normal(size=(*shape,4)); return q/np.linalg.norm(q,axis=-1,keepdims=True)


class Lattice:
    def __init__(self,shape):
        assert len(shape)==4 and all(n>=4 and n%2==0 for n in shape)
        self.shape=tuple(shape); self.V=math.prod(shape)
        ix=np.arange(self.V).reshape(shape)
        self.plus=[np.roll(ix,-1,axis=i).ravel() for i in range(4)]
        self.minus=[np.roll(ix,1,axis=i).ravel() for i in range(4)]
        self.parity=np.indices(shape).sum(axis=0).ravel()%2
        self.colors=[np.flatnonzero(self.parity==k) for k in (0,1)]
        self.pairs=list(combinations(range(4),2))

    def plaquettes(self,U):
        return np.stack([mul(mul(mul(U[i],U[j,self.plus[i]]),inv(U[i,self.plus[j]])),inv(U[j])) for i,j in self.pairs])

    def staples(self,U,i,s,beta,idx=None):
        if idx is None: idx=np.arange(self.V)
        B=np.zeros((len(idx),4))
        for j in range(4):
            if i==j: continue
            w=beta if 0 in (i,j) else s
            # Two paths from tail x to head x+i. Their dot products with
            # U_i(x) are the two literal incident plaquette traces.
            f=mul(mul(U[j,idx],U[i,self.plus[j][idx]]),inv(U[j,self.plus[i][idx]]))
            xj=self.minus[j][idx]
            b=mul(mul(inv(U[j,xj]),U[i,xj]),U[j,self.plus[i][xj]])
            B+=w*(f+b)
        return B

    def force_components(self,U,i,s,beta):
        """Six original incident gradient vectors; no independent force proxy."""
        parts=[]
        for j in range(4):
            if i==j: continue
            w=beta if 0 in (i,j) else s
            f=mul(mul(U[j],U[i,self.plus[j]]),inv(U[j,self.plus[i]]))
            xj=self.minus[j]
            b=mul(mul(inv(U[j,xj]),U[i,xj]),U[j,self.plus[i][xj]])
            for v in (f,b):
                parts.append(w*(v-np.sum(v*U[i],axis=-1,keepdims=True)*U[i]))
        return np.array(parts)

    def scores(self,U,s,beta):
        P=self.plaquettes(U)[...,0]
        asp=P[3:].sum()  # pair order 01,02,03,12,13,23
        at=P[:3].sum()
        f2=[]; lap=[]
        for i in range(4):
            B=self.staples(U,i,s,beta)
            qB=np.sum(U[i]*B,axis=-1)
            f2.append(np.sum(np.sum(B*B,axis=-1)-qB*qB))
            lap.append(3*qB.sum())
        return P,asp,at,np.array(f2),np.array(lap)

    def directional_rows(self,U,s,beta):
        """Unnormalized force squared and action Laplacian by original link."""
        fs=[]; ls=[]
        for i in range(4):
            B=self.staples(U,i,s,beta); qB=np.sum(U[i]*B,axis=-1)
            fs.append(np.sum(B*B,axis=-1)-qB*qB); ls.append(3*qB)
        return np.array(fs),np.array(ls)

    def sweep(self,U,s,beta,rng,active=None):
        for i in range(4):
            for idx in self.colors:
                if active is not None: idx=idx[active[i,idx]]
                if not len(idx): continue
                B=self.staples(U,i,s,beta,idx)
                t=np.linalg.norm(B,axis=-1)
                # p(z) proportional to exp(-z)*sqrt(z)*sqrt(1-z/(2t))
                # with z=t(1-x), for t>=1. Proposal Gamma(3/2,1).
                # For t<1 use uniform Haar accept exp(B.q-t).
                out=np.empty_like(B)
                small=np.flatnonzero(t<1)
                while len(small):
                    q=unit(rng,(len(small),)); acc=rng.random(len(small))<np.exp(np.sum(q*B[small],axis=-1)-t[small])
                    out[small[acc]]=q[acc]; small=small[~acc]
                big=np.flatnonzero(t>=1)
                while len(big):
                    z=rng.gamma(1.5,size=len(big)); u=rng.random(len(big))
                    acc=(z<2*t[big]) & (u*u<np.maximum(0,1-z/(2*t[big])))
                    ii=big[acc]; x=1-z[acc]/t[ii]; n=B[ii]/t[ii,None]
                    v=rng.normal(size=(len(ii),4)); v-=np.sum(v*n,axis=-1,keepdims=True)*n
                    v/=np.linalg.norm(v,axis=-1,keepdims=True)
                    out[ii]=x[:,None]*n+np.sqrt(np.maximum(0,1-x*x))[:,None]*v
                    big=big[~acc]
                U[i,idx]=out


def exact():
    checks=0
    def ck(a):
        nonlocal checks
        assert a, checks;checks+=1
    # Literal cubical incidence, all orientation Casimir budgets. Include
    # arbitrary signed orientation Laplacians and independent couplings.
    L=(4,4,4,6); sites=list(product(*(range(n) for n in L)))
    def shift(x,i):
        y=list(x);y[i]=(y[i]+1)%L[i];return tuple(y)
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
            ck(len(set(p))==4)
            ck(sum(1 if k else -1 for _,k in p)==(4 if i and j else 0))
            # Color update is nonincident even at periodic seams.
            ck((sum(x)%2)!=(sum(shift(x,j))%2))
            ck((sum(x)%2)!=(sum(shift(x,i))%2))
    # Localized weighted slice identity: weight spatial links by u(t),
    # temporal links by -(u(t)+u(t+1))/2. A temporal face cancels.
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
            for t in range(L[0]):
                def weight(e):
                    y,k=e;u=int(y[0]==t)
                    return Fraction(u) if k else -Fraction(u+int(shift(y,0)[0]==t),2)
                ck(sum(map(weight,p))==(4*int(x[0]==t) if i and j else 0))
    # Exact noncommuting Q8 force jets: normalized trace of each ordered
    # plaquette linear in every one of its four literal links, Casimir -3.
    def qm(a,b):
        w,x,y,z=a;t,u,v,r=b
        return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
    def qi(a):return (a[0],-a[1],-a[2],-a[3])
    def trace(q):return qm(qm(qm(q[0],q[1]),qi(q[2])),qi(q[3]))[0]
    q8=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    for q in product(q8,repeat=4):
        val=trace(q)
        for slot in range(4):
            lap=0
            for j in range(1,4):
                qq=list(q); e=tuple(int(i==j) for i in range(4));qq[slot]=qm(qm(e,e),q[slot]);lap+=trace(qq)
            ck(lap==-3*val)
        # adjoint trace chi_1/3=(4 val^2-1)/3, sphere Laplacian
        # of x^2 is 2|grad x|^2-6x^2=2-8x^2.
        ck(Fraction(4,3)*(2-8*val*val)==-8*Fraction(4*val*val-1,3))
    # Directional Casimir compensation of the full star Ward identity.
    # Exact rational weighted star budgets, including frustrated Q8 staples.
    for s,beta in ((Fraction(1),Fraction(2)),(Fraction(3,2),Fraction(3,2))):
        for i in range(4):
            weights=[beta]*6 if i==0 else [s]*4+[beta]*2
            B=sum(weights)
            for q in q8:
                for v in q8:
                    staples=[q,v,q8[0],q8[3],q8[6],q8[7]]
                    a=[sum(w*x[j] for w,x in zip(weights,staples)) for j in range(4)]
                    z=sum(q[j]*a[j] for j in range(4)); X=B-z
                    P=(B*B-sum(v*v for v in a))/2
                    h=sum(v*v for v in a)-z*z-3*z
                    ck(X*X+2*P+3*B+h==(2*B+3)*X)
                    ck(P>=0 and X>=0)
    # Exact algebra of ratio: contact cancels for each homogeneous mark.
    for d,e,g,h,s,c in product((Fraction(1,3),Fraction(2,5)),repeat=6):
        dd=(g+c*d)/(12*s);de=(h+c*e)/(12*s)
        ck((de*d-e*dd)/d**2==(h-e/d*g)/(12*s*d))
    return checks


def field_checks():
    lat=Lattice((4,4,4,6)); rng=np.random.default_rng(408)
    s,beta=1.7,2.4; U=unit(rng,(4,lat.V))
    P,A,C,F,L=lat.scores(U,s,beta)
    assert np.isclose(L[1:].sum()-L[0],12*s*A,atol=1e-9)
    assert np.isclose(L[0],6*beta*C,atol=1e-9)
    # Exact localized slice force identity on the full periodic field.
    ff,ll=lat.directional_rows(U,s,beta)
    tt=np.indices(lat.shape)[0].ravel()
    for t in range(lat.shape[0]):
        u=(tt==t).astype(float)
        w=np.stack([-(u+u[lat.plus[0]])/2,u,u,u])
        assert np.isclose(np.sum(w*ll),12*s*P[3:,tt==t].sum(),atol=1e-9)
    # Full continuous connected-force split. Test every slice weight and
    # a signed time filter; temporal single-face squares cancel exactly.
    diag=[];cross=[]
    for i in range(4):
        parts=lat.force_components(U,i,s,beta)
        diag.append(np.sum(parts*parts,axis=(0,2)))
        cross.append(sum(2*np.sum(parts[j]*parts[k],axis=-1) for j,k in combinations(range(6),2)))
    diag=np.array(diag);cross=np.array(cross)
    assert np.allclose(ff,diag+cross,rtol=1e-11,atol=1e-9)
    extra=1
    for coeff in list(np.eye(lat.shape[0]))+[np.array([1.,-2.,3.,-1.])]:
        u=coeff[tt];w=np.stack([-(u+u[lat.plus[0]])/2,u,u,u])
        self_term=4*s*s*np.sum(u*(1-P[3:]**2))
        assert np.isclose(np.sum(w*diag),self_term,rtol=1e-11,atol=1e-8)
        assert np.isclose(np.sum(w*ff),self_term+np.sum(w*cross),rtol=1e-11,atol=1e-8)
        extra+=2
    # Nonlinear compensated star identity on the complete original action.
    # The coefficient of EVERY temporal deficit is zero on arbitrary s>0,
    # not only at isotropy. No reference-Hessian substitution.
    Btot=np.array([6*beta,4*s+2*beta,4*s+2*beta,4*s+2*beta])[:,None]
    stars=[]; Xs=[]
    for i in range(4):
        B=lat.staples(U,i,s,beta); z=np.sum(U[i]*B,axis=-1)
        X=Btot[i,0]-z;pair=(Btot[i,0]**2-np.sum(B*B,axis=-1))/2
        stars.append(X*X+2*pair);Xs.append(X)
    stars=np.array(stars);Xs=np.array(Xs);hrows=ff-ll
    assert np.allclose(stars+hrows+3*Btot,(2*Btot+3)*Xs,rtol=1e-11,atol=1e-9)
    extra+=1
    for coeff in list(np.eye(lat.shape[0]))+[np.ones(lat.shape[0]),np.array([1.,-2.,3.,-1.])]:
        u=coeff[tt];w=np.stack([-(u+u[lat.plus[0]])/2,u,u,u])/(2*Btot+3)
        assert np.isclose(np.sum(w*(stars+hrows+3*Btot)),4*s*np.sum(u*(1-P[3:])),rtol=1e-11,atol=1e-8)
        extra+=1
    # Check action gradients directly in full noncommuting fields.
    h=1e-5; checks=2+lat.shape[0]+extra; maxerr=0
    for i in range(4):
        B=lat.staples(U,i,s,beta)
        for e in rng.choice(lat.V,8,replace=False):
            for j in (1,2,3):
                q=U[i,e].copy(); w=np.zeros(4);w[j]=1
                vals=[]
                for sign in (-1,1):
                    U[i,e]=mul(np.cos(h)*np.array([1.,0,0,0])+sign*np.sin(h)*w,q)
                    pp=lat.plaquettes(U)[...,0]; vals.append(-s*pp[3:].sum()-beta*pp[:3].sum())
                U[i,e]=q
                err=abs((vals[1]-vals[0])/(2*h)+np.dot(mul(w,q),B[e]));maxerr=max(maxerr,err)
                assert err<1e-7;checks+=1
    # Gauge invariance of exact full score and force squared, not only flat fields.
    for _ in range(5):
        g=unit(rng,(lat.V,));V=np.stack([mul(mul(g,U[i]),inv(g[lat.plus[i]])) for i in range(4)])
        p,a,c,f,l=lat.scores(V,s,beta)
        for x,y in ((p,P),(a,A),(c,C),(f,F),(l,L)):
            assert np.allclose(x,y,rtol=1e-11,atol=1e-9);checks+=1
    return checks,maxerr


def diagnostics(shape,s,beta,thermal,samples,skip,seed):
    lat=Lattice(shape); rng=np.random.default_rng(seed);U=unit(rng,(4,lat.V))
    # Spatial average of the literal fundamental/adjoint plaquette trace.
    # Same fixed mark on both time arcs, no per-configuration centering.
    # Nt>=16, central lag 5 and b=2 => all offsets distinct noncontact.
    assert shape[0]>=16
    offsets=np.array([1,3,5,7,9]); wd=np.array([0,1,-2,1,0]);we=np.array([1,-4,6,-4,1])
    out=[]
    for it in range(thermal+samples*skip):
        lat.sweep(U,s,beta,rng)
        if it<thermal or (it-thermal)%skip:continue
        P,A,C,F,L=lat.scores(U,s,beta)
        B=F[1:].sum()-F[0]
        assert np.isclose(L[1:].sum()-L[0],12*s*A,rtol=1e-11,atol=1e-8)
        vals=[]
        for mark in (P[3:],(4*P[3:]**2-1)/3):
            m=mark.reshape(3,shape[0],-1).mean(axis=(0,2))
            Cj=np.array([np.mean(m*np.roll(m,-int(k))) for k in offsets])
            vals.extend([wd@Cj,we@Cj])
        out.append([A,B,*vals])
    x=np.array(out)
    def stat(z):
        A,B,D,E,D1,E1=z.T
        def cov(a,b):return np.mean((a-a.mean())*(b-b.mean()))
        result=[A.mean()/(3*lat.V),B.mean()/(12*s*3*lat.V)]
        for d,e,c in ((D,E,24),(D1,E1,64)):
            result.extend([d.mean(),e.mean(),cov(d,A),cov(e,A),(cov(d,B)+c*d.mean())/(12*s),(cov(e,B)+c*e.mean())/(12*s)])
        return np.array(result)
    # Delete-one-block jackknife: diagnostic only, no independence/mixing
    # proof, estimates can be noise dominated. Do NOT infer rate from ratio.
    k=10; blocks=np.array_split(x,k); full=stat(x)
    jk=np.stack([stat(np.concatenate([b for i,b in enumerate(blocks) if i!=j])) for j in range(k)])
    err=np.sqrt((k-1)/k*np.sum((jk-jk.mean(axis=0))**2,axis=0))
    names=['mean_spatial_trace','mean_force_difference_normalized']
    for name in ('fund','adj'):
        names.extend([name+'_'+v for v in ('D','E','D_direct_deriv','E_direct_deriv','D_force_deriv','E_force_deriv')])
    return dict(shape=shape,s=s,beta=beta,thermal=thermal,samples=len(x),skip=skip,seed=seed,lag=5,b=2,
                estimate=dict(zip(names,full.tolist())),block_jackknife_se=dict(zip(names,err.tolist())),
                warning='Finite Monte Carlo diagnostic; no equilibrium/mixing certificate or physical-scale lower bound.')


def bridge_diagnostic(s,beta,outer,inner,burn,seed):
    """Actual reflection half-bridge diagnostic, with TWO independent
    conditional chains at each boundary. Cross products avoid the positive
    sample-mean-square bias for ideal independent stationary inner draws.
    Finite burn is not an exact equilibrium certificate. No rate promotion.
    """
    lat=Lattice((12,4,4,4)); rng=np.random.default_rng(seed)
    U=unit(rng,(4,lat.V)); tt=np.indices(lat.shape)[0].ravel();L=6
    active=np.stack([(tt<L),((tt>0)&(tt<L)),((tt>0)&(tt<L)),((tt>0)&(tt<L))])
    for _ in range(400): lat.sweep(U,s,beta,rng)
    rows=[]
    for k in range(outer):
        for _ in range(8):lat.sweep(U,s,beta,rng)
        vals=[]
        for rep in range(2):
            W=U.copy();W[active]=unit(rng,(int(active.sum()),))
            accum=[]
            for j in range(burn+inner):
                lat.sweep(W,s,beta,rng,active)
                if j<burn:continue
                # Evaluate spatial plaquettes in the ORIGINAL half, all
                # spatial interactions and both endpoint magnetic halves
                # fixed by the boundary. No independent plaquette law.
                P=lat.plaquettes(W)[3:,...,0].reshape(3,12,-1)
                m=P.mean(axis=(0,2));n=((4*P*P-1)/3).mean(axis=(0,2))
                accum.append([m[2]-m[4],m[1]-2*m[3]+m[5],n[2]-n[4],n[1]-2*n[3]+n[5]])
            vals.append(np.mean(accum,axis=0))
        rows.append(vals[0]*vals[1])
    r=np.array(rows); names=['fund_D','fund_E','adj_D','adj_E'];m=r.mean(axis=0)
    # Outer block means are NOT assumed to be independent. Descriptive
    # uncertainty only. Do not report ratio if denominator is unresolved.
    blocks=np.array_split(r,5);bm=np.stack([b.mean(axis=0) for b in blocks]);se=bm.std(axis=0,ddof=1)/np.sqrt(len(bm))
    return dict(shape=lat.shape,s=s,beta=beta,u=1,v=1,b=2,outer=outer,inner=inner,burn=burn,seed=seed,
        estimate=dict(zip(names,m.tolist())),descriptive_block_se=dict(zip(names,se.tolist())),
        warning='Conditional cross-product finite diagnostic; no proven mixing, no uniform physical lower bound.')


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--diagnostic',action='store_true');p.add_argument('--bridge',action='store_true');p.add_argument('--outer',type=int,default=24);p.add_argument('--inner',type=int,default=100);p.add_argument('--burn',type=int,default=60);p.add_argument('--samples',type=int,default=500);p.add_argument('--thermal',type=int,default=200);p.add_argument('--skip',type=int,default=1);p.add_argument('--s',type=float,default=2.4);p.add_argument('--beta',type=float,default=2.4);p.add_argument('--seed',type=int,default=408);args=p.parse_args()
    print('exact assertions:',exact());print('full field checks:',field_checks(),flush=True)
    if args.diagnostic:print(json.dumps(diagnostics((16,4,4,4),args.s,args.beta,args.thermal,args.samples,args.skip,args.seed),indent=2),flush=True)
    if args.bridge:print(json.dumps(bridge_diagnostic(args.s,args.beta,args.outer,args.inner,args.burn,args.seed),indent=2),flush=True)
