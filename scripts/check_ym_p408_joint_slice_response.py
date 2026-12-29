"""BA30--32: literal SU(2) slice curvature and weighted local inverse checks.
Synthetic compact configurations and quadratic inverse diagnostics, not Wilson sampling,
certified integration, continuum attenuation or proof of the Neumann estimate.
"""
import itertools as it
import numpy as np
from math import cosh

RNG=np.random.default_rng(369)
L=4
sites=list(it.product(range(L),repeat=3))
links=[(x,i) for x in sites for i in range(3)]
ix={e:k for k,e in enumerate(links)}
def shift(x,i):return tuple((v+(j==i))%L for j,v in enumerate(x))
faces=[[(ix[x,i],1),(ix[shift(x,i),j],1),(ix[shift(x,j),i],-1),(ix[x,j],-1)] for x in sites for i,j in ((0,1),(0,2),(1,2))]
I=[ix[x,i] for x in sites if max(x)<=1 for i in range(3)]
P=[p for p in faces if any(e in I for e,_ in p)]
N=sorted({e for p in P for e,_ in p}-set(I))
loc={e:j for j,e in enumerate(I)}
n=len(I)

def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
def conj(q):return q*np.array([1,-1,-1,-1])
def prod(qs):
    q=np.array([1.,0,0,0])
    for a in qs:q=mul(q,a)
    return q

def qchart(x):return np.r_[np.sqrt(1-x@x),x]
def randq(shape):
    x=RNG.normal(size=(*shape,4));return x/np.linalg.norm(x,axis=-1,keepdims=True)
def hol(W,p):return prod([W[e] if s==1 else conj(W[e]) for e,s in p])
def deficit(W,p):return .5*np.linalg.norm(hol(W,p)-np.array([1.,0,0,0]))**2

def reference():
    checks=0
    for _ in range(32):
        U=randq((len(links),));V=randq((len(links),));W=randq((len(links),))
        r=np.linalg.norm(U+V,axis=1)/2;M=(U+V)/(2*r[:,None]);F=2-2*r*np.sum(M*W,axis=1);T=2*(1-r)
        assert np.all(T<=F+1e-12);checks+=len(links)
        for p in P:
            assert deficit(M,p)<=5*(deficit(U,p)+sum(F[e] for e,_ in p)/2)+1e-12;checks+=1
        Wref=W.copy();Wref[I]=M[I]
        E=sum(deficit(M,p) for p in P)+sum(T[I])+sum(F[N])
        phi=sum(T[I])+sum(deficit(Wref,p) for p in P)
        assert phi<=21*E+1e-12;checks+=1
        assert E<=5*sum(deficit(U,p) for p in P)+12*sum(F[I+N])+1e-12;checks+=1
    return checks

def assemble(M,x,r,beta,Wext):
    W=Wext.copy();ds={};dds={}
    for e,j in loc.items():
        v=x[j];q=qchart(v);a=q[0];W[e]=mul(M[e],q)
        ds[e]=np.array([mul(M[e],np.r_[-v[k]/a,np.eye(3)[k]]) for k in range(3)])
        dds[e]=np.array([[mul(M[e],np.r_[-(float(k==l)/a+v[k]*v[l]/a**3),0.,0.,0.]) for l in range(3)] for k in range(3)])
    H=np.zeros((3*n,3*n));gram=H.copy();remainder=H.copy();pin=H.copy();haar=H.copy();maxdef=0.
    for e,j in loc.items():
        v=x[j];a=np.sqrt(1-v@v);sl=slice(3*j,3*j+3)
        pin[sl,sl]=2*beta*r[e]*(np.eye(3)/a+np.outer(v,v)/a**3)
        haar[sl,sl]=-np.eye(3)/a**2-2*np.outer(v,v)/a**4
    for p in P:
        qs=[W[e] if s==1 else conj(W[e]) for e,s in p];h=prod(qs);diff=h-np.array([1.,0,0,0]);maxdef=max(maxdef,np.linalg.norm(diff));derivs=[]
        for k,(e,s) in enumerate(p):
            if e not in loc:continue
            for a in range(3):
                v=ds[e][a] if s==1 else conj(ds[e][a]);q=qs.copy();q[k]=v
                derivs.append((k,e,s,a,3*loc[e]+a,v,prod(q)))
        for k,e,s,a,j,v,d in derivs:
            for l,f,t,b,i,vv,dd in derivs:
                q=qs.copy()
                if k==l:q[k]=dds[e][a,b] if s==1 else conj(dds[e][a,b])
                else:q[k]=v;q[l]=vv
                h2=prod(q);gram[j,i]+=beta*d@dd;remainder[j,i]+=beta*diff@h2
    H=pin+gram+remainder+haar
    return H,gram,remainder,pin,haar,maxdef

def energy(M,x,r,beta,Wext):
    W=Wext.copy()
    for e,j in loc.items():W[e]=mul(M[e],qchart(x[j]))
    return beta*(sum(2*(1-r[e]*np.sqrt(1-x[j]@x[j])) for e,j in loc.items())+sum(deficit(W,p) for p in P))+.5*np.log1p(-np.sum(x*x,axis=1)).sum()

def hessian():
    checks=0;mins=[];err=[];inv_rat=[];beta=1e6
    adj=np.zeros((n,n),bool)
    for p in P:
        ids=[loc[e] for e,_ in p if e in loc]
        for j,k in it.permutations(ids,2):adj[j,k]=True
    dist=np.full(n,100);dist[0]=0
    for _ in range(n):
        for j,k in zip(*np.where(adj)):dist[k]=min(dist[k],dist[j]+1)
    for trial in range(4):
        M=np.array([qchart(v) for v in RNG.normal(scale=1e-5,size=(len(links),3))]);Wext=np.array([mul(m,qchart(v)) for m,v in zip(M,RNG.normal(scale=1e-5,size=(len(links),3)))])
        x=RNG.normal(scale=2e-5,size=(n,3));r=1-RNG.uniform(0,1e-7,size=len(links))
        H,G,R,Pn,J,md=assemble(M,x,r,beta,Wext)
        assert md<1/128;checks+=1
        assert np.max(abs(H-H.T))<1e-7;checks+=1
        assert np.linalg.eigvalsh(G)[0]>-1e-7;checks+=1
        assert np.linalg.norm(R,2)<=64*beta*md+1e-7;checks+=1
        eig=np.linalg.eigvalsh(H)[0]/beta;assert eig>=1;mins.append(eig);checks+=1
        for j in range(n):
            row=0.
            for k in range(n):
                if j==k:continue
                b=H[3*j:3*j+3,3*k:3*k+3];val=np.linalg.norm(b,2);row+=val
                if not adj[j,k]:assert val<1e-8;checks+=1
            assert row<=48*beta+1e-6;checks+=1
        for _ in range(5):
            v=RNG.normal(size=x.shape);v/=np.linalg.norm(v);t=1e-5
            fd=(energy(M,x+t*v,r,beta,Wext)+energy(M,x-t*v,r,beta,Wext)-2*energy(M,x,r,beta,Wext))/t**2
            exact=v.ravel()@H@v.ravel();rel=abs(fd-exact)/exact
            assert rel<2e-4;err.append(rel);checks+=1
        w=np.repeat(np.exp(dist/16),3);HH=w[:,None]*H/w[None,:];sym=(HH+HH.T)/2
        assert np.linalg.eigvalsh(sym)[0]>=beta/2;checks+=1
        source=np.zeros(3*n);source[:3]=[1,0,0];u=np.linalg.solve(H,source);ratio=beta*np.linalg.norm(w*u)
        assert ratio<=2;inv_rat.append(ratio);checks+=1
    print('minimum chart Hessian / beta:',min(mins));print('maximum relative finite-difference Hessian error:',max(err));print('maximum weighted quadratic inverse beta*norm:',max(inv_rat));return checks

if __name__=='__main__':
    print('block links',n,'boundary links',len(N),'touched plaquettes',len(P))
    print('PASS original compact reference inequalities:',reference())
    print('PASS chart Hessian and weighted quadratic inverse checks:',hessian())
    assert 48*(cosh(1/16)-1)<.5
    print('PASS weighted commutator margin')
