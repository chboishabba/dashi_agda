#!/usr/bin/env python3
"""Exact first-shell Laurent lift of original square-free BCH vertex owner.
Formal t=i*p and z=exp(i*k).  Independent incidence replay of Chart(1),
Lift(1), Exact.fine/curvature/block; no replacement action or momentum grid.
"""
from collections import defaultdict
from itertools import product, combinations
from fractions import Fraction as Q
from math import gcd,lcm,factorial
import argparse,json
from pathlib import Path
import numpy as np
import sympy as S

Z=(0,)*4
LIM=2**63-1

def mx(x):return max(abs(int(x.min())),abs(int(x.max()))) if x.size else 0

def cap(x):assert x<=LIM,'integer overflow'

class R:
    def __init__(self,n,d=1):
        self.n=np.asarray(n,dtype=np.int64); self.d=int(d);assert self.d>0
        if self.d!=1:
            g=gcd(self.d,int(np.gcd.reduce(self.n.ravel(),initial=0)))
            if g>1:self.n=self.n//g;self.d//=g
    def __add__(a,b):
        d=lcm(a.d,b.d);u=d//a.d;v=d//b.d;cap(mx(a.n)*u+mx(b.n)*v)
        return R(a.n*u+b.n*v,d)
    def scale(a,b):
        b=Q(b);cap(mx(a.n)*abs(b.numerator));return R(a.n*b.numerator,a.d*b.denominator)
    def mul(a,b):
        cap(mx(a.n)*mx(b.n));return R(a.n*b.n,a.d*b.d)
    def cross(a,b):
        cap(2*mx(a.n)*mx(b.n));return R(np.cross(a.n,b.n),a.d*b.d)
    def sum(a,axis):
        cap(mx(a.n)*a.n.shape[axis]);return R(a.n.sum(axis=axis),a.d)
    def mean(a,axis):return a.sum(axis).scale(Q(1,a.n.shape[axis]))
    def at(a,k):return R(a.n[k],a.d)
    @staticmethod
    def matrix(a):
        d=lcm(*(int(x.q) for x in a));n=[int(x*d) for x in a];cap(max(map(abs,n),default=0));return R(np.array(n,np.int64).reshape(a.shape),d)

# Keys are (Taylor order, four Laurent exponents).  All coefficients rational.
def add(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=c[k]+v if k in c else v
    return {k:v for k,v in c.items() if np.any(v.n)}
def scale(a,s):return {k:v.scale(s) for k,v in a.items()}
def mp(a,f):return {k:f(v) for k,v in a.items()}
def mul(a,b,op=R.mul):
    c={}
    for k,v in a.items():
        for l,w in b.items():
            n=tuple(x+y for x,y in zip(k,l))
            if n[0]>2:continue
            z=op(v,w)
            if np.any(z.n):c[n]=c[n]+z if n in c else z
    return {k:v for k,v in c.items() if np.any(v.n)}
def plus(a,b):
    c=dict(a)
    for k,v in b.items():c[k]=add(c[k],v) if k in c else v
    return c
def scl(a,s):return {k:scale(v,s) for k,v in a.items()}
def bracket(a,b):
    c={}
    for i,x in a.items():
        for j,y in b.items():
            if i&j or (i|j).bit_count()>3:continue
            k=i|j;z=mul(x,y,R.cross);c[k]=add(c[k],z) if k in c else z
    return c
def bch(a,b):
    h=bracket(a,b);return plus(plus(plus(a,b),h),scl(plus(bracket(a,h),scl(bracket(b,h),-1)),Q(1,3)))
def phase(sh,freq,v):
    out={}; sh=np.asarray(sh);v=Q(v)
    for d in set(map(tuple,sh.reshape(-1,4))):
        m=np.all(sh==d,axis=-1).astype(np.int64)
        for j in range(3):
            c=(v*d[0])**j/Q(factorial(j))
            if c:
                key=(j,)+tuple(freq*x for x in d)
                z=R(m[...,None,None,None]).scale(c)
                out[key]=out[key]+z if key in out else z
    return out

def motion(angles,n):return {k:tuple(sum(a[j] for i,a in enumerate(angles) if k>>i&1) for j in range(2)) for k in range(1,1<<n)}
def colour(a,c):return R(a.n[...,None]*np.eye(3,dtype=np.int64)[c],a.d)
def jet(arr,c):return {(j,)+Z:colour(R.matrix(a).at((slice(None),0,None,None)),c) for j,a in enumerate(arr) if any(a)}
def const(a,c):return {(0,)+Z:colour(R(a),c)}

class Geometry:
    def __init__(self):
        sites=list(product(range(2),repeat=4)); axes=range(4);edges=[(x,i) for x in sites for i in axes];ids={e:i for i,e in enumerate(edges)}
        def step(x,i):return tuple((a+(j==i))%2 for j,a in enumerate(x))
        def shift(x,i):return tuple(int(j==i and x[i]==1) for j in axes)
        def free(p,i):return not(p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
        self.free=np.array([ids[e] for e in edges if free(*e)]);assert len(self.free)==45
        self.cross=np.array([i if x[i] else 4 for x,i in edges]);self.E=64
        self.l1=np.array([[ids[x,i] for x in sites] for i in axes]);self.l2=np.array([[ids[step(x,i),i] if x[i]==0 else 64 for x in sites] for i in axes]);self.r=np.array([[ids[step(x,i),i] if x[i] else 64 for x in sites] for i in axes]);self.rshift=np.array([[shift(x,i) for x in sites] for i in axes])
        self.faces=np.array([[ids[x,i],ids[step(x,i),k],ids[step(x,k),i],ids[x,k]] for x in sites for i,k in combinations(axes,2)])
        self.fshift=np.array([[Z,shift(x,i),shift(x,k),Z] for x in sites for i,k in combinations(axes,2)])
        # Literal linear average/pivot lift. Sparse Laurent matrices.
        rr=np.zeros((65,45),dtype=np.int64);rr[self.free,np.arange(45)]=1
        U={Z:16*rr[:64].copy()};V={Z:np.eye(5,dtype=np.int64)[self.cross,:4]}
        for i in axes:
            for a in range(16):
                for e,d in [(self.l1[i,a],Z),(self.l2[i,a],Z),(self.r[i,a],tuple(self.rshift[i,a]))]:
                    if d not in U:U[d]=np.zeros((64,45),dtype=np.int64)
                    U[d][self.cross==i]-=rr[e]
        def curl(X,den):
            C={}
            for d,m in X.items():
                for f in range(96):
                    for i,sgn in enumerate((1,1,-1,-1)):
                        k=tuple(a+b for a,b in zip(d,self.fshift[f,i]));C.setdefault(k,np.zeros((96,m.shape[1]),dtype=np.int64))[f]+=sgn*m[self.faces[f,i]]
            return {k:S.Matrix(v.tolist())/den for k,v in C.items() if np.any(v)}
        self.A=curl(U,16);self.B=curl(V,1)
        def evaljet(a):return [sum((m*Q(k[0]**j,factorial(j)) for k,m in a.items()),S.zeros(*next(iter(a.values())).shape)) for j in range(3)]
        def mm(a,b):return [sum((a[i]*b[j-i] for i in range(j+1)),S.zeros(a[0].rows,b[0].cols)) for j in range(3)]
        a=evaljet(self.A);b=evaljet(self.B);at=[(-1)**j*x.T for j,x in enumerate(a)];H=mm(at,a);G0=H[0].inv(method='DM');G1=-G0*H[1]*G0;G2=G0*H[1]*G0*H[1]*G0-G0*H[2]*G0
        self.T=[-x[:,1] for x in mm(mm([G0,G1,G2],at),b)];self.q=[S.eye(4)[:,1],S.zeros(4,1),S.zeros(4,1)]
        assert mm(H,[G0,G1,G2])==[S.eye(45),S.zeros(45),S.zeros(45)]
    def fine(self,v,q,mom):
        def scatter(a):
            n=np.zeros((65,)+a.n.shape[1:],dtype=np.int64);n[self.free]=a.n;return R(n,a.d)
        x={k:mp(a,scatter) for k,a in v.items()};l1={k:mp(a,lambda z:z.at(self.l1)) for k,a in x.items()};l2={k:mp(a,lambda z:z.at(self.l2)) for k,a in x.items()};r={k:mul(mp(a,lambda z:z.at(self.r)),phase(self.rshift,*mom[k])) for k,a in x.items()};lx=bch(l1,l2)
        qq={k:scale(mp(a,lambda z:z.at((slice(None),None))),-1) for k,a in q.items()};w={}
        for degree in (1,2,3):
            res=bch(bch(bch(lx,{k:mp(a,lambda z:z.at((slice(None),None))) for k,a in w.items()}),r),qq)
            for k,z in res.items():
                if k.bit_count()==degree:w[k]=scale(mp(z,lambda a:a.mean(1)),-1)
        def pivot(a):return R(np.concatenate((a.n,np.zeros((1,)+a.n.shape[1:],dtype=np.int64)),axis=0)[self.cross],a.d)
        return bch({k:mp(a,lambda z:z.at(slice(64))) for k,a in x.items()},{k:mp(a,pivot) for k,a in w.items()})
    def curvature(self,u,mom):
        f=[{k:scale(mul(mp(a,lambda z:z.at(self.faces[:,i])),phase(self.fshift[:,i],*mom[k])),sgn) for k,a in u.items()} for i,sgn in enumerate((1,1,-1,-1))]
        return bch(bch(bch(*f[:2]),f[2]),f[3])
    def block(self,lo,hi,quartic=False,c=0):
        v={1:jet(self.T,2)};q={1:jet(self.q,2)};eye=np.eye(45,dtype=np.int64)
        if quartic:
            v[2]=jet([(-1)**j*x for j,x in enumerate(self.T)],2);q[2]=jet(self.q,2);angles=[(0,1),(0,-1),(1,0),(-1,0)];xb,yb=4,8
        else:angles=[(0,1),(1,-1),(-1,0)];xb,yb=2,4
        v[xb]=const(eye[:,lo:hi,None],c if quartic else 1);v[yb]=const(eye[:,None,:],c if quartic else 0)
        mom=motion(angles,len(angles));f=self.curvature(self.fine(v,q,mom),mom);target=(1<<len(angles))-1
        def dotmask(a,b,mask):
            z={}
            for i,x in a.items():
                j=mask^i
                if i&mask==i and j in b:z=add(z,mp(mul(x,b[j]),lambda a:a.sum(-1)))
            return z
        result=scale(mp(dotmask(f,f,target),lambda a:a.sum(0)),Q(1,2))
        if quartic:
            f1={k:a for k,a in f.items() if k.bit_count()==1}
            for i in range(1,target):
                if i.bit_count()==2:result=add(result,scale(mp(mul(dotmask(f1,f1,i),dotmask(f1,f1,target^i)),lambda a:a.sum(0)),Q(-1,24)))
            result=scale(result,Q(1,2))
        return {k:S.Matrix(a.n.tolist()).T/a.d for k,a in result.items()}

def dump(a):return [[list(map(int,k)),[[str(v) for v in row] for row in m.tolist()]] for k,m in sorted(a.items())]
def load(a):return {tuple(k):S.Matrix([[S.Rational(v) for v in row] for row in m]) for k,m in a}
def gram(a):
    h={}
    for k,v in a.items():
        for l,w in a.items():
            n=tuple(y-x for x,y in zip(k,l));h[n]=h.get(n,S.zeros(v.cols))+v.T*w
    return {k:v for k,v in h.items() if not v.is_zero_matrix}
def node(a,k):return [sum((v*(-1)**(sum(x*y for x,y in zip(d[1:],k))%2) for d,v in a.items() if d[0]==j),S.zeros(*next(iter(a.values())).shape)) for j in range(3)]

def run():
    p=argparse.ArgumentParser();p.add_argument('--checkpoint',type=Path,required=True);p.add_argument('--chunk',type=int,default=5);p.add_argument('--max-chunks',type=int,default=0);a=p.parse_args();g=Geometry()
    out=json.loads(a.checkpoint.read_text()) if a.checkpoint.exists() else {'H':dump({(0,)+k:v for k,v in gram(g.A).items()}),'chunks':{}};done=0
    for kind in ['bubble','transverse','longitudinal']:
        for lo in range(0,45,a.chunk):
            hi=min(45,lo+a.chunk);key=f'{kind}:{lo}:{hi}'
            if key in out['chunks']:continue
            block=g.block(lo,hi,kind!='bubble',2 if kind=='longitudinal' else 0);out['chunks'][key]=dump(block)
            tmp=a.checkpoint.with_suffix('.tmp');tmp.write_text(json.dumps(out,separators=(',',':')));tmp.replace(a.checkpoint)
            print(key,len(block),flush=True);done+=1
            if a.max_chunks and done>=a.max_chunks:return
    print('COMPLETE Laurent vertices',flush=True)
if __name__=='__main__':run()
