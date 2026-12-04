#!/usr/bin/env python3
"""Second-order external momentum Taylor algebra for the actual lifted mixed-wave shell.
Coefficients are float64, internal quadrature is finite; no directed AF certificate.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from itertools import product
from functools import lru_cache
import argparse,json
import numpy as np
import torch as t
from check_ym_mixed_wave_generated import Lift, sites, plus, scale, CD, Mixed

# Arrays use the leading Taylor order 0,1,2; no factorials are omitted.
def mul(a,b,op=lambda x,y:x@y):
    stack=t.stack if isinstance(a,t.Tensor) else np.stack
    return stack([sum(op(a[i],b[j-i]) for i in range(j+1)) for j in range(3)])
def const(a):
    if isinstance(a,t.Tensor):return t.stack((a,t.zeros_like(a),t.zeros_like(a)))
    return np.stack((a,np.zeros_like(a),np.zeros_like(a)))
def inv(a):
    g=np.linalg.inv(a[0]);return np.stack((g,-g@a[1]@g,g@a[1]@g@a[1]@g-g@a[2]@g))
def adj(a):return a.conj().swapaxes(-1,-2)
def phase(sh,k,s):
    z=np.exp(1j*(sh@k));d=1j*s*sh[...,0];return np.stack((z,z*d,z*d*d/2))
def bracket(a,b):
    out={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j or (i|j).bit_count()>3:continue
            z=mul(x,y,t.linalg.cross);k=i|j;out[k]=out[k]+z if k in out else z
    return out
def bch(a,b):
    h=bracket(a,b);return plus(plus(plus(a,b),h),scale(plus(bracket(a,h),scale(bracket(b,h),-1)),1/3))

class TaylorLift(Lift):
    def linear(self,k,s):
        ch=self.ch;R=self.R
        avg=(const(R[ch.l1]+R[ch.l2])+phase(self.rshift,k,s)[...,None]*R[ch.r]).mean(axis=2)
        U=const(R[:ch.E])-self.V@avg;V=const(self.V)
        def curl(X):return sum(sgn*mul(phase(self.fshift[:,i],k,s)[...,None],X[:,ch.faces[:,i]],lambda a,b:a*b) for i,sgn in enumerate((1,1,-1,-1)))
        return U,V,curl(U),curl(V)
    def lift(self,v,q,mom):
        ch=self.ch;x={k:t.zeros((3,ch.E+1,3),dtype=CD).index_copy(1,t.as_tensor(ch.free),a.reshape(3,-1,3).to(CD)) for k,a in v.items()}
        l1={k:z[:,ch.l1] for k,z in x.items()};l2={k:z[:,ch.l2] for k,z in x.items()}
        r={k:mul(t.as_tensor(phase(self.rshift,*mom[k]))[...,None],z[:,ch.r],lambda a,b:a*b) for k,z in x.items()};lx=bch(l1,l2)
        qq={k:-a.reshape(3,ch.C,1,3) for k,a in q.items()};w={}
        for degree in (1,2,3):
            res=bch(bch(bch(lx,{k:z[:,:,None,:] for k,z in w.items()}),r),qq)
            for k,z in res.items():
                if k.bit_count()==degree:w[k]=-z.mean(2)
        wp={k:t.cat((z,t.zeros((3,1,3),dtype=CD)),1)[:,ch.cross] for k,z in w.items()}
        return bch({k:z[:,:ch.E] for k,z in x.items()},wp)
    def curvature(self,u,mom):
        f=[{k:sgn*mul(t.as_tensor(phase(self.fshift[:,i],*mom[k]))[...,None],z[:,self.ch.faces[:,i]],lambda a,b:a*b) for k,z in u.items()} for i,sgn in enumerate((1,1,-1,-1))]
        return bch(bch(bch(*f[:2]),f[2]),f[3])

class Taylor(Mixed):
    def __init__(self,depth):
        assert 1<=depth<=2;self.depth=depth;self.lifts=[TaylorLift(2**j) for j in reversed(range(depth))];self.base=self.lifts[-1]
    @lru_cache(maxsize=512)
    def symbols(self,k,s):
        _,_,A,B=self.base.linear(np.array(k),s);H=mul(adj(A),A);G=inv(H);T=-mul(mul(G,adj(A)),B);F=mul(A,T)+B;return G,T,mul(adj(F),F)
    @lru_cache(maxsize=32)
    def history(self,k,s):
        angle=np.array(k);m=self.lifts[0].m;ss=sites(m);N=m**4;waves=(angle+2*np.pi*ss)/m;z=np.exp(1j*ss@waves.T)/np.sqrt(N);d=1j*s*ss[:,0,None]/m;E=np.stack((z,z*d,z*d*d/2))
        gs,ts,ks=zip(*(self.symbols(tuple(w),s/m) for w in waves))
        def alias(a):
            a=np.stack(a,axis=1);shape=(N*a.shape[2],N*a.shape[3]);out=[]
            for n in range(3):
                out.append(sum(np.einsum('xi,iab,yi->xayb',E[i],a[j],E[n-i-j].conj(),optimize=True).reshape(shape) for i in range(n+1) for j in range(n-i+1)))
            return np.stack(out)
        G,T,K=alias(gs),alias(ts),alias(ks);out=[(G,T,K)]
        for lift in self.lifts[1:]:
            U,V,_,_=lift.linear(angle,s);H=mul(mul(adj(U),K),U);B=mul(mul(adj(U),K),V);G=inv(H);T=-mul(G,B);K=mul(mul(adj(V),K),V+mul(U,T));out.append((G,T,K))
        return out
    def coefficient(self,angles,q,rel):
        n=len(angles);target=(1<<n)-1;mom={k:(sum((angles[i][0] for i in range(n) if k>>i&1),np.zeros(4)),sum(angles[i][1] for i in range(n) if k>>i&1)) for k in range(1,target+1)}
        for j in reversed(range(self.depth)):
            v={k:mul(t.as_tensor(self.history(tuple(mom[k][0]),mom[k][1])[j][1]),a) for k,a in q.items()};v=plus(v,rel[j]);q=self.lifts[j].lift(v,q,mom)
        f=self.lifts[0].curvature(q,mom)
        def dotmask(a,b,mask):
            z=None
            for i,x in a.items():
                j=mask^i
                if i&mask!=i or j not in b:continue
                val=mul(x,b[j],lambda a,b:(a*b).sum(-1));z=val if z is None else z+val
            return z
        result=dotmask(f,f,target).sum(1)/2
        if n==4:
            f1={k:v for k,v in f.items() if k.bit_count()==1}
            for i in range(1,target):
                if i.bit_count()==2:result-=mul(dotmask(f1,f1,i),dotmask(f1,f1,target^i),lambda a,b:a*b).sum(1)/24
        return result
    def block(self,k,quartic=False,colour=0,q=None,p0=None,velocity=1.):
        no=self.lifts[-1].ch.n;ns=[l.ch.n for l in self.lifts];y=t.zeros(no,requires_grad=True);x=t.zeros(no if quartic else sum(ns),requires_grad=True);e=t.eye(3,dtype=CD);q=const(self.external()) if q is None else q;zero=np.zeros(4) if p0 is None else p0
        if quartic:
            angles=[(zero,velocity),(-zero,-velocity),(k,0),(-k,0)];qq={1:q,2:q.conj()};rel=[{} for _ in ns];rel[-1]={4:const(x[:,None]*e[colour]),8:const(y[:,None]*e[colour])}
        else:
            angles=[(zero,velocity),(k-zero,-velocity),(-k,0)];qq={1:q};rel=[];offset=0
            for z in ns:rel.append({2:const(x[offset:offset+z,None]*e[1])});offset+=z
            rel[-1][4]=const(y[:,None]*e[0])
        s=self.coefficient(angles,qq,rel)
        def hess(s):
            gy=t.autograd.grad(s,y,create_graph=True,retain_graph=True)[0];out=[]
            for i in range(0,no,8):out.append(t.autograd.grad(gy,x,t.eye(no)[i:i+8],is_grads_batched=True,retain_graph=True)[0].detach().numpy())
            return np.concatenate(out)
        # At real sign phases the Taylor coefficients alternate real/imaginary:
        # all lifted stencil coefficients are real, and phases are +/-1 at p=0.
        sign_node=np.max(abs(np.sin(k)))<1e-12 and np.max(abs(np.sin(zero)))<1e-12 and max(float(q[0].imag.abs().max()),float(q[1].real.abs().max()),float(q[2].imag.abs().max()))<1e-12
        R=np.stack([((1j*hess(z.imag) if i%2 else hess(z.real)) if sign_node else hess(z.real)+1j*hess(z.imag)) for i,z in enumerate(s)]);return R/2 if quartic else R
    def integrand(self,k,q=None,p0=None,velocity=1.):
        p0=np.zeros(4) if p0 is None else p0;G=self.history(tuple(k),0)[-1][0];hi=self.history(tuple(k-p0),-velocity);B=self.block(k,q=q,p0=p0,velocity=velocity);R=self.block(k,True,0,q,p0,velocity);Z=self.block(k,True,2,q,p0,velocity);td=.5*np.trace(mul(G,2*R+Z),axis1=1,axis2=2).real;debts=[];off=0
        for j,(g,_,_) in enumerate(hi):
            m=g.shape[1];b=B[:,:,off:off+m];off+=m;debts.append(-np.trace(mul(mul(mul(G,b),g),adj(b)),axis1=1,axis2=2).real*(.5 if j==self.depth-1 else 1.))
        return td,np.array(debts)
    def haar(self,q=None,p0=None,velocity=1.):
        ch=self.lifts[-1].ch;q=const(self.external().numpy()) if q is None else q.detach().numpy();q=q[:,:,2,None];p0=np.zeros(4) if p0 is None else p0;v=mul(self.history(tuple(p0),velocity)[-1][1],q)[...,0];x=np.zeros((3,ch.E+1),complex);x[:,ch.free]=v;l=x[:,ch.l1]+x[:,ch.l2];r=mul(x[:,ch.r],phase(self.lifts[-1].rshift,p0,velocity),lambda a,b:a*b)
        return (mul(v.conj(),v,lambda a,b:a*b).sum(1)/3+4*(mul(l.conj(),r,lambda a,b:a*b).mean(2)-mul(l.mean(2).conj(),r.mean(2),lambda a,b:a*b)).sum(1)).real

def run(depth,M,max_nodes):
    h=Taylor(depth);rows=[]
    for n in product(range(M),repeat=4):
        if max_nodes and len(rows)>=max_nodes:break
        k=2*np.pi*np.array(n)/M;td,ds=h.integrand(k);rows.append(td+ds.sum(0));print('node',n,'tadpole',td.tolist(),'debts',ds.tolist(),'sum',rows[-1].tolist(),flush=True)
    v=np.mean(rows,axis=0)+h.haar();print('TAYLOR',json.dumps({'depth':depth,'grid':M,'nodes':len(rows),'complete':len(rows)==M**4,'coefficient':v.tolist(),'haar':h.haar().tolist()}),flush=True)
    if depth==2 and M==1:assert abs(v[0]+3.3770833333333385)<1e-8 and abs(v[1])<1e-8 and abs(v[2]+.9762664)<1e-4
    if depth==1 and M==1:assert abs(v[2]-.28743489583332615)<1e-8
    return v
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=2);p.add_argument('--grid',type=int,default=1);p.add_argument('--max-nodes',type=int,default=0);a=p.parse_args();run(a.depth,a.grid,a.max_nodes)
