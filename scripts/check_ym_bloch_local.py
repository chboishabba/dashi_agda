#!/usr/bin/env python3
"""Local Bloch assembly of actual averaged one-loop external Taylor jets.
Floating quadrature diagnostics; no certified beta coefficient.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
from itertools import product, combinations
import numpy as np
import jax
jax.config.update('jax_enable_x64',True)
import jax.numpy as j
from check_ym_averaged_full_loop import bch
axes=range(4); offsets=list(product((0,1),repeat=4))
def step(x,i):return tuple(a+(k==i) for k,a in enumerate(x))
def label(x,i):return tuple(a//2 for a in x),tuple(a%2 for a in x),i
def free(p,i):return not (p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
ids={v:k for k,v in enumerate((p,i) for p in offsets for i in axes if free(p,i))}
class Stencil:
    def __init__(self):
        faces=[[(p,i),(step(p,i),k),(step(p,k),i),(p,k)] for p in offsets for i,k in combinations(axes,2)]
        links=sorted(set(e for f in faces for e in f));qs=sorted({(label(x,i)[0],i) for x,i in links if x[i]%2});paths=[]
        for b,i in qs:
            row=[]
            for p in offsets:
                x=tuple(2*a+t for a,t in zip(b,p));y=step(x,i)
                row.append(((x,i),(y,i) if p[i]==0 else None,(y,i) if p[i] else None))
            paths.append(row)
        vs=sorted({(b,ids[p,i]) for x,i in set(links)|{e for row in paths for path in row for e in path if e is not None} for b,p,i in [label(x,i)] if (p,i) in ids});n=len(vs);vi={e:k for k,e in enumerate(vs)};qi={e:k for k,e in enumerate(qs)}
        def ix(e):
            if e is None:return n
            b,p,i=label(*e);return vi.get((b,ids.get((p,i),-1)),n)
        self.l1,self.l2,self.r=(np.array([[ix(path[i]) for path in row] for row in paths]) for i in range(3))
        self.cross=np.array([qi[label(x,i)[0],i] if x[i]%2 else len(qs) for x,i in links]);self.rel=np.array([ix(e) for e in links]);self.faces=np.array([[links.index(e) for e in f] for f in faces]);self.n=n
        R=np.eye(n+1)[:,:n];avg=(R[self.l1]+R[self.l2]+R[self.r]).mean(axis=1);J=np.eye(len(qs)+1)[self.cross,:len(qs)]
        curl=lambda x:x[self.faces[:,0]]+x[self.faces[:,1]]-x[self.faces[:,2]]-x[self.faces[:,3]]
        self.A=curl(R[self.rel]-J@avg);self.B=curl(J)
        self.vs=np.array([b for b,i in vs]);self.vt=np.array([i for b,i in vs]);self.qs=np.array([b for b,i in qs]);self.qt=np.array([i for b,i in qs]);print('local stencil',n,len(qs),len(faces),flush=True)
    def action(self,v,q):
        x=j.concatenate((v,j.zeros((1,3))),axis=0);z=j.zeros_like(x)
        lx=bch((x[self.l1],z[self.l1],z[self.l1]),(x[self.l2],z[self.l2],z[self.l2]));rx=(x[self.r],z[self.r],z[self.r]);qq=tuple(a[:,None,:] for a in (-q,j.zeros_like(q),j.zeros_like(q)))
        w1=q-j.mean(lx[0]+rx[0],axis=1);wz=j.zeros_like(w1)
        def res(w):return bch(bch(bch(lx,tuple(a[:,None,:] for a in w)),rx),qq)
        w2=-j.mean(res((w1,wz,wz))[1],axis=1);w3=-j.mean(res((w1,w2,wz))[2],axis=1)
        wp=tuple(j.concatenate((a,j.zeros((1,3))),axis=0)[self.cross] for a in (w1,w2,w3));u=bch((x[self.rel],z[self.rel],z[self.rel]),wp)
        fs=[tuple(sgn*a[self.faces[:,k]] for a in u) for k,sgn in enumerate((1,1,-1,-1))];f1,f2,f3=bch(bch(bch(fs[0],fs[1]),fs[2]),fs[3]);norm=j.sum(f1*f1,axis=1)
        return j.stack((j.sum(norm)/2,j.sum(f1*f2),j.sum(f1*f3)+j.sum(f2*f2)/2-j.sum(norm*norm)/24))
    def haar(self,v):
        x=np.r_[v,0.];keep=np.all(self.qs==0,axis=1);l=x[self.l1[keep]]+x[self.l2[keep]];r=x[self.r[keep]]
        return np.sum(v[np.all(self.vs==0,axis=1)]**2)/3+4*np.sum((l*r).mean(axis=1)-l.mean(axis=1)*r.mean(axis=1))
def conv(a,b):return [sum(a[i]@b[k-i] for i in range(k+1)) for k in range(3)]
def inv(a):
    g=np.linalg.inv(a[0]);return [g,-g@a[1]@g,g@a[1]@g@a[1]@g-g@a[2]@g]
def lift(s,typ,n,z,mu):
    P=np.zeros((len(typ),n),complex);P[np.arange(len(typ)),typ]=np.exp(s@z);r=s[:,mu,None];return [P,r*P,r*r*P/2]
def symbols(st,z,mu):
    a=[st.A@P for P in lift(st.vs,st.vt,45,z,mu)];b=[st.B@P for P in lift(st.qs,st.qt,4,z,mu)]
    am=[(-1)**i*(st.A@P).T for i,P in enumerate(lift(st.vs,st.vt,45,-z,mu))];return a,b,am
def vertices(st,mu,nu):
    a,b,am=symbols(st,np.zeros(4),mu);v=[-x[:,nu] for x in conv(inv(conv(am,a)),conv(am,b))];assert np.max(abs(v[0]))<1e-12
    V=[x.real for x in conv(lift(st.vs,st.vt,45,np.zeros(4),mu),v)];Q=[x[:,nu].real for x in lift(st.qs,st.qt,4,np.zeros(4),mu)];n=st.n
    @jax.jit
    def batch(v,q,dirs):
        def gs(x):return jax.jacrev(st.action,0)(x,q)
        return jax.vmap(lambda d:jax.jvp(gs,(v,),(d,))[1])(dirs)
    def hess(v,q):
        vv=np.zeros((n,3));qq=np.zeros((len(q),3));vv[:,2]=v;qq[:,2]=q;out=[]
        for k in range(0,n,16):
            ds=np.zeros((16,n,3));m=min(16,n-k);ds[np.arange(m),k+np.arange(m),0]=1;out.append(np.asarray(batch(vv,qq,ds))[:m])
        X=np.concatenate(out);assert np.max(abs(X[:,0,:,0]-st.A.T@st.A))<1e-10
        h1=X[:,1,:,1];h2=X[:,2,:,0];f=st.A@v+st.B@q;hz=-.5*st.A.T@(f[:,None]**2*st.A)
        assert np.max(abs(h1+h1.T))<1e-10;assert np.max(abs(h2-h2.T))<1e-10
        return h1,2*h2+hz,f
    h=[hess(v,q) for v,q in zip(V,Q)];mix=hess(V[0]+V[2],Q[0]+Q[2]);H=[x[0] for x in h];Z0=h[0][1];Z2=mix[1]-h[0][1]-h[2][1]-h[1][1]
    assert np.max(abs(h[0][2]))<1e-10
    rep_t=10/24*h[1][2]**2;h0=st.haar(V[0]);h2=st.haar(V[0]+V[2])-h0-st.haar(V[2])-st.haar(V[1]);r=st.vs[:,mu,None];s=r.T
    X=[H[0],H[1]-r*H[0],H[2]-r*H[1]+r*r*H[0]/2];Y=[H[0],-H[1]+s*H[0],H[2]-s*H[1]+s*s*H[0]/2]
    # Independent real alternating external phase on the old M=2 carrier.
    z=1j*np.pi*np.eye(4)[mu];a,b,am=symbols(st,z,mu);v=-np.linalg.solve(am[0]@a[0],am[0]@b[0])[:,nu]
    vv=(lift(st.vs,st.vt,45,z,mu)[0]@v).real;qq=lift(st.qs,st.qt,4,z,mu)[0][:,nu].real
    hp,zp,fp=hess(vv,qq);mp=(-1.)**st.vs[:,mu,None];xx=laurent(st,mp*hp);yy=laurent(st,mp.T*hp);zz=laurent(st,zp);total=0.
    for k in product(range(2),repeat=4):
        k=1j*np.pi*np.array(k);a,_,am=symbols(st,k,mu);g=np.linalg.inv(am[0]@a[0]);a,_,am=symbols(st,k+z,mu);gp=np.linalg.inv(am[0]@a[0]);total+=np.real(.5*np.trace(g@evaluate(zz,k))+.5*np.trace(gp@evaluate(xx,k)@g@evaluate(yy,k)))
    alt=total/16+st.haar(vv);print('alternating per cell',alt,flush=True)
    if (mu,nu)==(0,1):assert abs(16*alt+54.017658730158686)<1e-9
    return X,Y,Z0,Z2,rep_t,h0,h2
def laurent(st,mat):
    ds=st.vs[None,:,:]-st.vs[:,None,:];out={};rr=np.broadcast_to(st.vt[:,None],mat.shape);cc=np.broadcast_to(st.vt[None,:],mat.shape)
    for d in np.unique(ds.reshape(-1,4),axis=0):
        m=np.all(ds==d,axis=2);a=np.zeros((45,45));np.add.at(a,(rr[m],cc[m]),mat[m])
        if np.any(a):out[tuple(d)]=a
    return out
def evaluate(rows,z):return sum((np.exp(np.dot(d,z))*a for d,a in rows.items()),np.zeros((45,45),complex))
def quadrature(st,verts,mu,M):
    X,Y,Z0,Z2,rep,h0,h2=verts;lx=[laurent(st,x) for x in X];ly=[laurent(st,y) for y in Y];lz0=laurent(st,Z0);lz2=laurent(st,Z2);total=np.zeros(5)
    for k in product(range(M),repeat=4):
        z=2j*np.pi*np.array(k)/M;a,b,am=symbols(st,z,mu);g=inv(conv(am,a));G=g[0];x=[evaluate(row,z) for row in lx];y=[evaluate(row,z) for row in ly];gk=[G,np.zeros_like(G),np.zeros_like(G)];bubble=conv(conv(conv(g,x),gk),y)
        total+=np.real([.5*np.trace(G@evaluate(lz0,z)),.5*np.trace(bubble[0]),.5*np.trace(G@evaluate(lz2,z)),.5*np.trace(bubble[2]),np.dot(np.diag(a[0]@G@am[0]),rep)])
    td0,bb0,td2,bb2,dt2=total/M**4;print('M',M,'constant',td0+bb0+h0,'tadpole p2',-td2,'bubble p2',-bb2,'haar p2',-h2,'Gamma p2',-(td2+bb2+h2),'direct p2',-dt2,'adjoint per CA',(-(td2+bb2+h2)-1.8*(-dt2))/8,flush=True)
if __name__=='__main__':
    import sys
    mu=int(sys.argv[1]);nu=int(sys.argv[2]);st=Stencil();verts=vertices(st,mu,nu);print('vertices assembled',flush=True)
    for M in map(int,sys.argv[3:]):quadrature(st,verts,mu,M)
