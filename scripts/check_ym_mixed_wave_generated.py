#!/usr/bin/env python3
"""Lifted mixed-wave native generated outer shell, finite internal quadrature.
Actual nonperiodic external wave; real-p differences are diagnostics only.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import argparse
from itertools import product
from functools import lru_cache
import numpy as np
import torch as t
from check_ym_two_depth_generated import Chart

t.set_num_threads(1);t.set_default_dtype(t.float64);CD=t.complex128

def sites(m):return np.array(list(product(range(m),repeat=4)))
def plus(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c[k]+v if k in c else v
    return c
def scale(a,s):return {k:s*v for k,v in a.items()}
def bracket(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j or (i|j).bit_count()>3:continue
            k=i|j;z=t.linalg.cross(x,y);out[k]=out[k]+z if k in out else z
    return out
def bch(a,b):
    h=bracket(a,b)
    return plus(plus(plus(a,b),h),scale(plus(bracket(a,h),scale(bracket(b,h),-1)),1/3))

class Lift:
    def __init__(self,m):
        self.ch=ch=Chart(m);self.m=m;L=2*m;ss=sites(L)
        self.rshift=np.zeros(ch.r.shape+(4,),int)
        for n in range(ch.C):
            axis=n%4
            for j,e in enumerate(ch.l1[n]):
                if ss[e//4,axis]==L-1:self.rshift[n,j,axis]=1
        self.fshift=np.zeros(ch.faces.shape+(4,),int)
        for n,f in enumerate(ch.faces):
            x=ss[f[0]//4];i=f[0]%4;k=f[3]%4
            if x[i]==L-1:self.fshift[n,1,i]=1
            if x[k]==L-1:self.fshift[n,2,k]=1
        self.R=np.zeros((ch.E+1,ch.n));self.R[ch.free,np.arange(ch.n)]=1
        self.V=ch.V.toarray()
    @staticmethod
    def phase(sh,k):return np.exp(1j*(sh@k))
    def linear(self,k):
        ch=self.ch;R=self.R
        avg=(R[ch.l1]+R[ch.l2]+self.phase(self.rshift,k)[...,None]*R[ch.r]).mean(axis=1)
        U=R[:ch.E]-self.V@avg
        def curl(X):return sum(s*self.phase(self.fshift[:,i],k)[:,None]*X[ch.faces[:,i]] for i,s in enumerate((1,1,-1,-1)))
        return U,self.V,curl(U),curl(self.V)
    def lift(self,v,q,mom):
        ch=self.ch
        x={k:t.zeros((ch.E+1,3),dtype=CD).index_copy(0,t.as_tensor(ch.free),a.reshape(-1,3).to(CD)) for k,a in v.items()}
        l1={k:z[ch.l1] for k,z in x.items()};l2={k:z[ch.l2] for k,z in x.items()}
        r={k:z[ch.r]*t.as_tensor(self.phase(self.rshift,mom[k]))[...,None] for k,z in x.items()};lx=bch(l1,l2)
        qq={k:-a.reshape(ch.C,1,3) for k,a in q.items()};w={}
        for degree in (1,2,3):
            res=bch(bch(bch(lx,{k:z[:,None,:] for k,z in w.items()}),r),qq)
            for k,z in res.items():
                if k.bit_count()==degree:w[k]=-z.mean(1)
        wp={k:t.cat((z,t.zeros((1,3),dtype=CD)),0)[ch.cross] for k,z in w.items()}
        return bch({k:z[:ch.E] for k,z in x.items()},wp)
    def curvature(self,u,mom):
        f=[{k:sgn*z[self.ch.faces[:,i]]*t.as_tensor(self.phase(self.fshift[:,i],mom[k]))[:,None] for k,z in u.items()} for i,sgn in enumerate((1,1,-1,-1))]
        return bch(bch(bch(*f[:2]),f[2]),f[3])

class Mixed:
    def __init__(self,depth):
        # Dense supercell aliases for depth 1/2; not a scalable depth-3 runtime.
        assert 1<=depth<=2;self.depth=depth;self.lifts=[Lift(2**j) for j in reversed(range(depth))];self.base=self.lifts[-1]
    @lru_cache(maxsize=512)
    def symbols(self,k):
        U,V,A,B=self.base.linear(np.array(k));H=A.conj().T@A;G=np.linalg.inv(H);T=-G@A.conj().T@B;F=A@T+B
        return G,T,F.conj().T@F
    @lru_cache(maxsize=32)
    def history(self,k):
        angle=np.array(k);m=self.lifts[0].m;ss=sites(m);N=m**4;waves=(angle+2*np.pi*ss)/m;E=np.exp(1j*ss@waves.T)/np.sqrt(N)
        gs,ts,ks=zip(*(self.symbols(tuple(w)) for w in waves))
        def alias(a):
            a=np.stack(a);return np.einsum('xi,iab,yi->xayb',E,a,E.conj(),optimize=True).reshape(N*a.shape[1],N*a.shape[2])
        G=alias(gs);T=alias(ts);K=alias(ks);out=[(G,T,K)]
        for lift in self.lifts[1:]:
            U,V,_,_=lift.linear(angle);H=U.conj().T@K@U;B=U.conj().T@K@V;G=np.linalg.inv(H);T=-G@B;K=V.conj().T@K@(V+U@T);out.append((G,T,K))
        return out
    def coefficient(self,angles,q,rel):
        n=len(angles);target=(1<<n)-1;mom={k:sum((angles[i] for i in range(n) if k>>i&1),np.zeros(4)) for k in range(1,target+1)}
        for j in reversed(range(self.depth)):
            v={k:t.as_tensor(self.history(tuple(mom[k]))[j][1])@a for k,a in q.items()}
            v=plus(v,rel[j]);q=self.lifts[j].lift(v,q,mom)
        f=self.lifts[0].curvature(q,mom)
        def dotmask(a,b,mask):
            z=None
            for i,x in a.items():
                j=mask^i
                if i&mask!=i or j not in b:continue
                val=(x*b[j]).sum(-1);z=val if z is None else z+val
            return z
        result=dotmask(f,f,target).sum()/2
        if n==4:
            f1={k:v for k,v in f.items() if k.bit_count()==1}
            for i in range(1,target):
                if i.bit_count()==2:result-=(dotmask(f1,f1,i)*dotmask(f1,f1,target^i)).sum()/24
        return result
    def external(self):
        q=t.zeros((4,3),dtype=CD);q[1,2]=1;return q
    def block(self,p,k,quartic=False,colour=0,q=None):
        no=self.lifts[-1].ch.n;ns=[l.ch.n for l in self.lifts];y=t.zeros(no,requires_grad=True);x=t.zeros(no if quartic else sum(ns),requires_grad=True);e=t.eye(3,dtype=CD);q=self.external() if q is None else q
        if quartic:
            angles=[p,-p,k,-k];qq={1:q,2:q.conj()};rel=[{} for _ in ns];rel[-1]={4:x[:,None]*e[colour],8:y[:,None]*e[colour]}
        else:
            angles=[p,k-p,-k];qq={1:q};rel=[];offset=0
            for z in ns:
                rel.append({2:x[offset:offset+z,None]*e[1]});offset+=z
            rel[-1][4]=y[:,None]*e[0]
        s=self.coefficient(angles,qq,rel)
        def hess(s):
            gy=t.autograd.grad(s,y,create_graph=True,retain_graph=True)[0];out=[]
            for i in range(0,no,8):out.append(t.autograd.grad(gy,x,t.eye(no)[i:i+8],is_grads_batched=True,retain_graph=True)[0].detach().numpy())
            return np.concatenate(out)
        R=hess(s.real)+1j*hess(s.imag)
        return R/2 if quartic else R
    @lru_cache(maxsize=32)
    def stiffness_history(self,k):
        # Replay the literal positive operators, not an inverse of a rounded G.
        angle=np.array(k);m=self.lifts[0].m;ss=sites(m);N=m**4
        waves=(angle+2*np.pi*ss)/m;E=np.exp(1j*ss@waves.T)/np.sqrt(N)
        hs=[]
        for w in waves:
            _,_,A,_=self.base.linear(w);hs.append(A.conj().T@A)
        a=np.stack(hs)
        H=np.einsum('xi,iab,yi->xayb',E,a,E.conj(),optimize=True).reshape(N*45,N*45)
        out=[H];hist=self.history(k)
        for j,lift in enumerate(self.lifts[1:]):
            U,_,_,_=lift.linear(angle);out.append(U.conj().T@hist[j][2]@U)
        return tuple(out)

    def integrand(self,p,k,q=None,bubble_spaces=None,bubble_receipts=None):
        G=self.history(tuple(k))[-1][0];hi=self.history(tuple(k-p));B=self.block(p,k,q=q);R=self.block(p,k,True,0,q);Z=self.block(p,k,True,2,q)
        td=.5*np.trace(G@(2*R+Z)).real;debts=[];off=0
        if bubble_spaces is not None:
            from ym_bubble_reopening import BubbleSpace
            HL=self.stiffness_history(tuple(k))[-1]
            HR=self.stiffness_history(tuple(k-p))
        for j,(g,_,_) in enumerate(hi):
            m=g.shape[0];b=B[:,off:off+m];off+=m
            factor=.5 if j==self.depth-1 else 1.
            if bubble_spaces is None:
                value=np.trace(G@b@g@b.conj().T).real
            else:
                # Spaces are private to this history/coordinate ordering and
                # internal momentum/shell; each new p/q is residual-gated.
                key=(self.depth,tuple(k),j)
                if key not in bubble_spaces:bubble_spaces[key]=BubbleSpace()
                value,receipt=bubble_spaces[key].evaluate(HL,HR[j],b)
                if bubble_receipts is not None:
                    bubble_receipts.append(dict(receipt,shell=j,shape=list(b.shape),
                        p=list(map(float,p)),k=list(map(float,k)),signed_factor=-factor))
            debts.append(-factor*value)
        assert off==B.shape[1]
        return float(td),[float(v) for v in debts]
    def haar(self,p,q=None):
        ch=self.lifts[-1].ch;q=self.external() if q is None else q;v=self.history(tuple(p))[-1][1]@q.numpy()[:,2];x=np.zeros(ch.E+1,complex);x[ch.free]=v;l=x[ch.l1]+x[ch.l2];r=x[ch.r]*self.lifts[-1].phase(self.lifts[-1].rshift,p)
        return float(np.vdot(v,v).real/3+4*np.sum((l.conj()*r).mean(1)-l.mean(1).conj()*r.mean(1)).real)

def run(depth,M,ps):
    h=Mixed(depth);vals=[]
    for a in ps:
        p=np.array([a,0,0,0]);rows=[]
        for n in product(range(M),repeat=4):
            k=2*np.pi*np.array(n)/M;row=h.integrand(p,k);rows.append(row);print('node',n,'p',a,'tadpole/debts',row,flush=True)
        value=np.mean([td+sum(ds) for td,ds in rows])+h.haar(p);vals.append(value)
        print('outer mixed-wave quadrature',depth,M,a,value,flush=True)
        if depth==2 and M==1 and a==0:assert abs(value+3.3770833333333385)<1e-8
    if ps[0]==0:
        for p,v in zip(ps[1:],vals[1:]):print('finite-grid difference quotient',p,(v-vals[0])/p**2,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--depth',type=int,default=2);ap.add_argument('--grid',type=int,default=1);ap.add_argument('p',type=float,nargs='*',default=[0.]);a=ap.parse_args();run(a.depth,a.grid,a.p)
