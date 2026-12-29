#!/usr/bin/env python3
"""Actual native averaged SU2 two-depth regular classical jets, finite torus.
Uses the tree/pivot and implicit BCH chart of check_ym_averaged_full_loop.py.
Float64 diagnostic, not an adjoint marginal or interacting certificate.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
os.environ.setdefault('OMP_NUM_THREADS','1')
from itertools import product, combinations
import numpy as np
import scipy.sparse as sp
import torch as t
t.set_num_threads(1); t.set_default_dtype(t.float64)

def bch(x,y):
    a,b,c=x;d,e,f=y;h=t.linalg.cross(a,d)
    return a+d,b+e+h,c+f+t.linalg.cross(a,e)+t.linalg.cross(b,d)+(t.linalg.cross(a,h)-t.linalg.cross(d,h))/3

def fft(a,M):return np.fft.fftn(a.reshape((M,)*4+a.shape[1:]),axes=(0,1,2,3)).reshape(a.shape)
def ifft(a,M):return np.fft.ifftn(a.reshape((M,)*4+a.shape[1:]),axes=(0,1,2,3)).reshape(a.shape).real

def apply(K,x,M):
    return ifft(K@fft(x,M),M)

def tapply(K,x,M):
    shape=x.shape; z=t.fft.fftn(x.reshape((M,)*4+shape[1:]),dim=(0,1,2,3)).reshape(shape)
    y=K@z
    return t.fft.ifftn(y.reshape((M,)*4+y.shape[1:]),dim=(0,1,2,3)).reshape(y.shape).real

class Chart:
    def __init__(self,M):
        self.M=M;L=2*M;axes=range(4);blocks=list(product(range(M),repeat=4));offs=list(product(range(2),repeat=4));sites=list(product(range(L),repeat=4))
        edges=[(x,i) for x in sites for i in axes];ids={e:k for k,e in enumerate(edges)};coarse=[(x,i) for x in blocks for i in axes];ci={e:k for k,e in enumerate(coarse)}
        step=lambda x,i:tuple((a+(k==i))%L for k,a in enumerate(x))
        def free(p,i):return not(p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
        self.free=np.array([ids[tuple(2*a+b for a,b in zip(x,p)),i] for x in blocks for p in offs for i in axes if free(p,i)])
        self.E=len(edges);self.C=len(coarse);self.n=len(self.free);assert self.n==45*M**4
        self.cross=np.array([ci[tuple(a//2 for a in x),i] if x[i]%2 else self.C for x,i in edges]);l1=[];l2=[];r=[]
        for b,i in coarse:
            a1=[];a2=[];a3=[]
            for p in offs:
                x=tuple(2*a+v for a,v in zip(b,p));y=step(x,i)
                a1.append(ids[x,i]);a2.append(ids[y,i] if p[i]==0 else self.E);a3.append(ids[y,i] if p[i] else self.E)
            l1.append(a1);l2.append(a2);r.append(a3)
        self.l1,self.l2,self.r=map(np.array,(l1,l2,r));self.faces=np.array([[ids[x,i],ids[step(x,i),k],ids[step(x,k),i],ids[x,k]] for x in sites for i,k in combinations(axes,2)])
        R=sp.csr_matrix((np.ones(self.n),(self.free,np.arange(self.n))),shape=(self.E+1,self.n));J=sp.eye(self.C+1,format='csr')[self.cross,:self.C]
        avg=sum((R[a[:,i]] for a in (self.l1,self.l2,self.r) for i in range(16)),sp.csr_matrix((self.C,self.n)))/16
        self.U=R[:self.E]-J@avg;self.V=J
        D=sp.csr_matrix((np.tile([1,1,-1,-1],len(self.faces)),(np.repeat(np.arange(len(self.faces)),4),self.faces.ravel())),shape=(len(self.faces),self.E))
        self.A=D@self.U;self.B=D@self.V
        # Output face order is site order; reorganize into coarse blocks.
        si={x:k for k,x in enumerate(sites)};self.faceorder=np.array([6*si[tuple(2*a+b for a,b in zip(x,p))]+i for x in blocks for p in offs for i in range(6)])
    def jets(self,v,q):
        x=tuple(t.zeros((self.E+1,3)).index_copy(0,t.as_tensor(self.free),a.reshape(-1,3)) for a in v);q=tuple(a.reshape(-1,3) for a in q)
        lx=bch(tuple(a[self.l1] for a in x),tuple(a[self.l2] for a in x));rx=tuple(a[self.r] for a in x);qq=tuple(-a[:,None,:] for a in q)
        w1=q[0]-(lx[0]+rx[0]).mean(1);z=t.zeros_like(w1)
        def res(w):return bch(bch(bch(lx,tuple(a[:,None,:] for a in w)),rx),qq)
        w2=-res((w1,z,z))[1].mean(1);w3=-res((w1,w2,z))[2].mean(1)
        wp=tuple(t.cat((a,t.zeros((1,3))),0)[self.cross] for a in (w1,w2,w3))
        return tuple(a.reshape(-1,4,3) for a in bch(tuple(a[:self.E] for a in x),wp))
    def action(self,v,q):
        u=tuple(a.reshape(-1,3) for a in self.jets(v,q));f=[tuple(s*a[self.faces[:,k]] for a in u) for k,s in enumerate((1,1,-1,-1))]
        a,b,c=bch(bch(bch(*f[:2]),f[2]),f[3]);n=(a*a).sum(-1)
        return t.stack((n.sum()/2,(a*b).sum(),(a*c).sum()+(b*b).sum()/2-(n*n).sum()/24))

class Inner:
    def __init__(self,ch):
        self.ch=ch;M=ch.M;N=M**4
        a=fft(ch.A[ch.faceorder,:45].toarray().reshape(N,96,45),M);b=fft(ch.B[ch.faceorder,:4].toarray().reshape(N,96,4),M)
        ah=a.conj().transpose(0,2,1);H=ah@a;G=np.linalg.inv(H);T=-G@ah@b;F=a@T+b
        self.H=H;self.G=t.from_numpy(G);self.T=t.from_numpy(T);self.K=F.conj().transpose(0,2,1)@F
        assert np.max(abs(H@G-np.eye(45)))<1e-10
        print('inner relative spectrum',np.linalg.eigvalsh(H).min(),np.linalg.eigvalsh(H).max(),flush=True)
    def lin(self,q):return tapply(self.T,q,self.ch.M)
    def inv(self,g):return tapply(self.G,g,self.ch.M)
    def quad(self,q):return (q*tapply(t.from_numpy(self.K),q,self.ch.M)).sum()/2

def zeros(x):return (x,t.zeros_like(x),t.zeros_like(x))
def grad(s,x):return t.autograd.grad(s,x,create_graph=False)[0]
def norm(x):return float(t.linalg.vector_norm(x))

def run(M):
    outer=Chart(M);inner=Inner(Chart(2*M));N=M**4;N1=(2*M)**4
    # Actual generated relative Hessian U* K1 U, mixed block U* K1 V.
    def kernel(X):
        inp=X.toarray().reshape(N1,4,-1);y=apply(inner.K,inp,2*M).reshape(outer.E,-1)
        return fft((outer.U.T@y).reshape(N,45,-1),M)
    H=kernel(outer.U[:,:45]);B=kernel(outer.V[:,:4]);assert np.max(abs(H-H.conj().transpose(0,2,1)))<1e-10
    G=np.linalg.inv(H);T=-G@B;Gt=t.from_numpy(G);Tt=t.from_numpy(T)
    print('outer generated spectrum',np.linalg.eigvalsh(H).min(),np.linalg.eigvalsh(H).max(),flush=True)
    for name in ('commuting','noncommuting','mixed','random'):
        q=t.zeros((N,4,3));sites=list(product(range(M),repeat=4));phase=t.tensor([(-1.)**x[0] for x in sites]);q[:,1,2]=phase
        if name!='commuting':q[:,2,0]=1
        if name=='mixed':q[:,0,1]=.375*phase;q[:,3,2]=.25
        if name=='random':q=t.from_numpy(np.random.default_rng(369).integers(-3,4,size=(N,4,3))/4)
        v=tapply(Tt,q,M).detach().requires_grad_();u=outer.jets(zeros(v),zeros(q));w=inner.lin(u[0]);s=inner.ch.action((w,inner.lin(u[1]),inner.lin(u[2])),u)
        # Cubic gradient in actual composed chart, before either nonlinear stationary correction.
        gv=grad(s[1],v);v2=-tapply(Gt,gv,M)
        # Inner independent relative residual at linear saddle (includes chart q2).
        w0=w.detach().requires_grad_();g=grad(inner.ch.action(zeros(w0),zeros(u[0].detach()))[1],w0);w2=-inner.inv(g)
        inner_cost=(g*w2).sum()/2;outer_cost=(gv*v2).sum()/2
        predicted=s[2].detach()+inner_cost+outer_cost
        # Independent direct composed original Wilson polynomial at the nested quadratic saddle.
        uu=outer.jets((v.detach(),v2,t.zeros_like(v)),zeros(q));ww=(inner.lin(uu[0]),inner.lin(uu[1])+w2,inner.lin(uu[2]));actual=inner.ch.action(ww,uu)
        # verify linear stationarity and second-order stationarity by completing the square.
        res_outer=tapply(t.from_numpy(H),v.detach(),M)+tapply(t.from_numpy(B),q,M)
        assert norm(res_outer)<1e-9
        assert norm(tapply(t.from_numpy(H),v2,M)+gv)<1e-9
        assert norm(tapply(t.from_numpy(inner.H),w2,2*M)+g)<1e-9
        assert abs(float(actual[2]-predicted))<1e-8
        assert abs(float((actual[1]-s[1]).detach()))<1e-8 and abs(float((actual[0]-s[0]).detach()))<1e-8
        print(name,'S2,S3,S4',actual.detach().numpy().tolist(),'uncorrected S4',float(s[2].detach()),'inner tree',float(inner_cost),'outer tree',float(outer_cost),'residuals',norm(res_outer),flush=True)
    # Literal original linear curvature marks: nested Gaussian covariance and
    # independent joint inverse residual on the actual composed fibre.
    A=inner.ch.A;D=inner.ch.B@outer.U;mark_ids=[0,1,len(inner.ch.faces)//2,len(inner.ch.faces)-1]
    gx=A[mark_ids].T.toarray();gy=D[mark_ids].T.toarray();
    X=apply(inner.G.numpy(),gx.reshape(N1,45,-1),2*M).reshape(gx.shape)
    # Cross block C=A^T D, keep it matrix-free.
    h=gy-D.T@(A@X);Y=apply(G,h.reshape(N,45,-1),M).reshape(gy.shape)
    Xjoint=X-apply(inner.G.numpy(),(A.T@(D@Y)).reshape(N1,45,-1),2*M).reshape(gx.shape)
    f=A@Xjoint+D@Y;res=max(np.max(abs(A.T@f-gx)),np.max(abs(D.T@f-gy)))
    integrated=gx.T@X;surviving=h.T@Y;joint=gx.T@Xjoint+gy.T@Y
    assert res<1e-9 and np.max(abs(joint-integrated-surviving))<1e-9
    assert np.linalg.eigvalsh(integrated).min()>-1e-10 and np.linalg.eigvalsh(surviving).min()>-1e-10
    print('original curvature mark traces',np.trace(integrated),np.trace(surviving),'joint residual',res,flush=True)
    print('PASS actual two-depth finite classical jets and Gaussian marks; no loop or uniform norm claim',M,flush=True)
if __name__=='__main__':
    import sys
    for M in map(int,sys.argv[1:] or ['1','2']):run(M)
