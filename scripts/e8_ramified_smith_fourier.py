#!/usr/bin/env python3
"""Original E8 ramified/Smith adapter to PR1576 selected FFT, exact modular reference.

Johl Brown / DASHI, ChatGPT-assisted; classical Smith and Cooley-Tukey.
No physical or native GPU performance claim. Original E8 Gram/U/R and
Eisenstein chart from #1579; existing Fourier arithmetic from #1576.
"""
from itertools import product
from math import prod
from dashi_extension_fourier_reference import fft, selected, check_root
from exceptional_e8_centralizer_transport import e8_data, R

def mv(a,x):
    return tuple(sum(v*w for v,w in zip(row,x)) for row in a)
def mm(a,b):
    return tuple(tuple(sum(v*w for v,w in zip(row,col)) for col in zip(*b)) for row in a)
def tr(a):
    return tuple(zip(*a))
def ident(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def power(a,n):
    out=ident(len(a))
    while n:
        if n&1: out=mm(out,a)
        a=mm(a,a); n//=2
    return out
def add(a,b):
    return tuple(x+y for x,y in zip(a,b))
def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))
def flatten(x,shape):
    a=0
    for v,m in zip(x,shape): a=a*m+v
    return a

class E8SmithPlan:
    def __init__(self,depth,q,root):
        if not isinstance(depth,int) or depth<0: raise ValueError("invalid depth")
        self.depth,self.q,self.root=depth,q,root
        self.shape=tuple(3**((depth+(i%2))//2) for i in range(8))
        self.order=max(self.shape); self.size=prod(self.shape)
        check_root(root,self.order,q)
        g,_,w=e8_data()
        self.G=tuple(tuple(map(int,row)) for row in g)
        w=tuple(tuple(map(int,row)) for row in w)
        self.R=tuple(tuple(map(int,row)) for row in R)
        I=ident(8)
        self.D=tuple(sub(a,b) for a,b in zip(I,w))
        self.B=tuple(sub(a,b) for a,b in zip(I,mm(w,w)))
        M=tr(tuple(v for i in range(4) for v in (I[i],mv(w,I[i]))))
        N=((1,0,0,0,0,-1,0,0),(0,0,0,0,0,-1,1,0),
           (0,1,0,0,0,0,-1,-1),(0,0,0,0,0,0,-1,0),
           (0,0,1,0,-1,0,0,-1),(0,0,0,0,-1,1,0,0),
           (0,0,0,1,-1,0,-1,0),(0,0,0,0,-1,0,0,1))
        S=tuple(tuple(v+int(i%2==1 and j==i-1) for j,v in enumerate(row)) for i,row in enumerate(I))
        Si=tuple(tuple(v-int(i%2==1 and j==i-1) for j,v in enumerate(row)) for i,row in enumerate(I))
        self.H,self.Hi=mm(S,N),mm(M,Si)
        if mm(self.H,self.Hi)!=I or mm(self.Hi,self.H)!=I:
            raise ValueError("original chart inverse mismatch")
        lam=tuple(tuple((int(j==i+1) if i%2==0 else 3*int(j==i)-3*int(j==i-1)) for j in range(8)) for i in range(8))
        if mm(mm(self.H,self.D),self.Hi)!=lam: raise ValueError("original refinement mismatch")
        self.den=3**depth
        self.phase_rows=mm(mm(self.G,power(self.B,depth)),self.Hi)
        # Verify both rectangular ideal inclusions (integer witnesses).
        rect=tuple(tuple(m*int(i==j) for j in range(8)) for i,m in enumerate(self.shape))
        a=mm(mm(self.H,power(self.B,depth)),mm(self.Hi,rect))
        b=mm(mm(self.H,power(self.D,depth)),self.Hi)
        if any(v%self.den for row in a for v in row) or any(v%m for m,row in zip(self.shape,b) for v in row):
            raise ValueError("period ideal mismatch")
        self.rep=tuple(mv(self.R,tuple((j//3**i)%3 for i in range(4))) for j in range(81))
        self.steps=tuple(tuple(mv(mm(self.H,power(self.D,n)),x) for x in self.rep) for n in range(depth))
    def chart(self,index):
        if not 0<=index<self.size: raise ValueError("spatial label out of range")
        x=(0,)*8
        for step in self.steps:
            index,d=divmod(index,81); x=add(x,step[d])
        return tuple(v%m for v,m in zip(x,self.shape))
    def frequency(self,k):
        if len(k)!=8: raise ValueError("eight integral lattice coordinates required")
        row=mv(tr(self.phase_rows),k)
        values=tuple(v*m for v,m in zip(row,self.shape))
        if any(v%self.den for v in values): raise ValueError("nonintegral dual label")
        return tuple((v//self.den)%m for v,m in zip(values,self.shape))
    def permutation(self):
        p=[flatten(self.chart(i),self.shape) for i in range(self.size)]
        if len(set(p))!=self.size: raise ValueError("chart collision")
        return p
    def gather(self,x):
        if len(x)!=self.size: raise ValueError("field length mismatch")
        y=[0]*self.size
        for i,j in enumerate(self.permutation()): y[j]=x[i]%self.q
        return y
    def axes(self,x,inverse=False):
        a=list(x); stride=1
        for m in reversed(self.shape):
            z=pow(self.root,self.order//m,self.q)
            if inverse: z=pow(z,-1,self.q)
            for start in range(0,self.size,m*stride):
                for off in range(stride):
                    ids=range(start+off,start+off+m*stride,stride)
                    for j,v in zip(ids,fft([a[k] for k in ids],z,self.q)): a[j]=v
            stride*=m
        if inverse:
            inv=pow(self.size,-1,self.q); a=[v*inv%self.q for v in a]
        return a
    def forward(self,x):
        return self.axes(self.gather(x))
    def inverse(self,y):
        if len(y)!=self.size: raise ValueError("spectrum length mismatch")
        a=self.axes(y,True)
        return [a[j] for j in self.permutation()]
    def select(self,x,labels):
        # Acquire requested global lattice frequencies, not arbitrary
        # independent ramified-digit axes. The input gather is still dense.
        ks={tuple(k):self.frequency(k) for k in labels}
        if not ks: return {}
        a=self.gather(x)
        def go(data,shape,requested):
            if not shape: return {():data[0]%self.q}
            m=shape[0]; stride=prod(shape[1:])
            tails={k[1:] for k in requested}
            rows=[go(data[i*stride:(i+1)*stride],shape[1:],tails) for i in range(m)]
            z=pow(self.root,self.order//m,self.q)
            out={}
            for tail in tails:
                first={k[0] for k in requested if k[1:]==tail}
                for j,v in selected([row[tail] for row in rows],z,self.q,first).items(): out[(j,)+tail]=v
            return out
        out=go(a,self.shape,set(ks.values()))
        return {k:out[v] for k,v in ks.items()}

def run():
    q=109
    for n in range(3):
        order=3**((n+1)//2)
        z=next(a for a in range(1,q) if pow(a,order,q)==1 and (order==1 or pow(a,order//3,q)!=1))
        p=E8SmithPlan(n,q,z)
        x=[(7*i*i+11*i+19)%q for i in range(p.size)]
        y=p.forward(x)
        assert p.inverse(y)==x
        labels=[tuple((i*j+j*j)%7-3 for j in range(8)) for i in range(13)]
        actual=p.select(x,labels)
        for k,v in actual.items():
            a=p.frequency(k)
            assert v==y[flatten(a,p.shape)]
            assert v==sum(t*pow(z,sum(h*b*(p.order//m) for h,b,m in zip(a,p.chart(i),p.shape)),q) for i,t in enumerate(x))%q
        print("PASS",n,p.size,len(actual))
if __name__=="__main__": run()
