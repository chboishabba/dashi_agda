#!/usr/bin/env python3
"""PNP target-conditioned trellis on Cut79's original binary spectral fibre.
Exact rational input, integer physical mass. A cap refusal is not zero mass.
PNP donors: check_pnp_affine_normal_components.py::canon (verbatim),
check_pnp_target_trellis.py (suffix membership / crossing rank, adapted F3->F2).
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from random import Random
from check_cut79_binary_fibre import gram, BinaryFibre
from check_cut73_root_ticket import walk

# Original PNP canonical affine normal owner, blob 8b5a9f1170d3cce5bdf51e92684df2d790213380.
def canon(rows):
    B={}
    for a,b in rows:
        for i in sorted(B,reverse=True):
            if a>>i&1:u,v=B[i];a^=u;b^=v
        if not a:
            if b:return None
            continue
        i=a.bit_length()-1
        for j,(u,v) in list(B.items()):
            if u>>i&1:B[j]=(u^a,v^b)
        B[i]=(a,b)
    return tuple(B[i] for i in sorted(B,reverse=True))

def parity(x):return x.bit_count()&1

def member(B,x):
    while x:
        y=B.get(x.bit_length()-1)
        if y is None:return False
        x^=y
    return True

def insert(B,x):
    B=B.copy()
    while x:
        i=x.bit_length()-1
        if i not in B:B[i]=x;break
        x^=B[i]
    return B

class Refusal(Exception):pass

class Term:
    """c*(-1)^dot(phase,x) on the literal GF2 affine fibre."""
    def __init__(self,m,rows=(),phase=0,c=1):
        self.m=m; self.phase=phase; self.c=Q(c)
        assert 0<=phase<1<<m and all(0<=a<1<<m and b in (0,1) for a,b in rows)
        self.rows=canon(rows)
    def value(self,x):
        if self.rows is None or any(parity(a&x)!=b for a,b in self.rows):return Q(0)
        return self.c*(-1 if parity(self.phase&x) else 1)
    def gate(self,kind,i,j=None):
        """Actual logical X, Z, CNOT, SWAP; pullback of a self-inverse map."""
        assert 0<=i<self.m
        if self.rows is None:return self
        if kind=='X':return Term(self.m,[(a,b^(a>>i&1)) for a,b in self.rows],self.phase,self.c*(-1 if self.phase>>i&1 else 1))
        if kind=='Z':return Term(self.m,self.rows,self.phase^(1<<i),self.c)
        assert j is not None and 0<=j<self.m and i!=j
        if kind=='CNOT':f=lambda a:a^(((a>>j)&1)<<i)
        elif kind=='SWAP':f=lambda a:a^((((a>>i)^(a>>j))&1)*((1<<i)|(1<<j)))
        else:raise ValueError(kind)
        return Term(self.m,[(f(a),b) for a,b in self.rows],f(self.phase),self.c)

class PairTrellis:
    def __init__(self,a,b,order):
        self.order=tuple(order); self.m=a.m; assert a.rows is not None and b.rows is not None
        self.target=sum(v<<i for i,(_,v) in enumerate(a.rows+b.rows))
        self.cols=[(sum(((u>>j)&1)<<i for i,(u,_) in enumerate(a.rows)),sum(((u>>j)&1)<<(i+len(a.rows)) for i,(u,_) in enumerate(b.rows))) for j in order]
        self.suffix=[{}]*(self.m+1)
        for i in range(self.m-1,-1,-1):
            x,y=self.cols[i];self.suffix[i]=insert(insert(self.suffix[i+1],x),y)
        prefix={}; self.width=[]; rank=len(self.suffix[0]); assert member(self.suffix[0],self.target)
        for i,(x,y) in enumerate(self.cols):
            prefix=insert(insert(prefix,x),y); self.width.append(len(prefix)+len(self.suffix[i+1])-rank)
        self.phase=[((a.phase>>j)&1,(b.phase>>j)&1) for j in order]
    def read(self,masks,meter):
        z={self.target:1}
        for i,((u,v),(p,q),j) in enumerate(zip(self.cols,self.phase,self.order)):
            local=meter.local[masks[j]];nxt={}
            for k,w in z.items():
                for x,y in product(range(2),repeat=2):
                    meter.pay(); t=local[x][y]
                    if not t:continue
                    s=k^(u if x else 0)^(v if y else 0)
                    if not member(self.suffix[i+1],s):continue
                    t*=(-1 if (p*x+q*y)&1 else 1)
                    nxt[s]=nxt.get(s,0)+w*t
            z={s:w for s,w in nxt.items() if w}
            assert len(z)<=1<<self.width[i]
            meter.peak=max(meter.peak,len(z))
        return z.get(0,0)

class AffineObserver:
    def __init__(self,groups,terms,order=None,cap=10_000_000):
        self.groups=tuple(groups);m=len(groups);self.d=2*m
        assert sorted(j for g in groups for j in g)==list(range(self.d)) and all(t.m==m for t in terms)
        order=tuple(range(m)) if order is None else tuple(order);assert sorted(order)==list(range(m))
        terms=[t for t in terms if t.rows is not None and t.c]
        D=lcm(*(t.c.denominator for t in terms)); self.scale=(D*6**m)**2
        self.pairs=[(int(a.c*D)*int(b.c*D)*(1 if i==j else 2),PairTrellis(a,b,order)) for i,a in enumerate(terms) for j,b in enumerate(terms) if i<=j]
        self.owner={j:(i,k) for i,g in enumerate(groups) for k,j in enumerate(g)}
        e=((1,0),(0,1));self.local={mask:tuple(tuple(gram(x,y,mask) for y in e) for x in e) for mask in product((None,0,1,2),repeat=2)}
        self.masks=[(None,None)]*m;self.p=();self.reads=0;self.work=0;self.peak=1;self.cap=cap
        self.width=max((max(t.width,default=0) for _,t in self.pairs),default=0)
    def pay(self):
        if self.work>=self.cap:raise Refusal('trellis transition cap')
        self.work+=1
    def pins(self,x):
        i,j=self.owner[len(self.p)];a=list(self.masks);b=list(a[i]);b[j]=x;a[i]=tuple(b);return a
    def read(self,p):
        if p==self.p:masks=self.masks
        else:
            assert p[:-1]==self.p and len(p)==len(self.p)+1;masks=self.pins(p[-1])
        self.reads+=1
        v=sum(c*t.read(masks,self) for c,t in self.pairs);assert v>=0;return v
    def advance(self,x):self.masks=self.pins(x);self.p+=(x,)

# Independent literal physical field, no trellis or Gram contraction.
def dense(groups,terms):
    m=len(groups);out={};r=(1,0,-1)
    for p in product(range(3),repeat=2*m):
        f=sum(sum(t.value(x) for t in terms)*prod(r[p[g[0] if x>>i&1 else g[1]]] for i,g in enumerate(groups)) for x in range(1<<m))/6**m
        out[p]=f*f
    return out

def main():
    rng=Random(80);gates=masses=routes=0
    for m in range(1,4):
        groups=tuple((i,m+i) for i in range(m))
        for _ in range(5):
            terms=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-2,3),3)) for _ in range(2)]
            for k,t in enumerate(terms):
                for _ in range(6):
                    i=rng.randrange(m);j=(i+1)%m;kind=rng.choice(('X','Z','CNOT','SWAP') if m>1 else ('X','Z'))
                    s=t.gate(kind,i,j)
                    for x in range(1<<m):
                        y=x
                        if kind=='X':y^=1<<i
                        if kind=='CNOT':y^=((x>>i)&1)<<j
                        if kind=='SWAP':y^=((((x>>i)^(x>>j))&1)*((1<<i)|(1<<j)))
                        assert s.value(x)==t.value(y)*(-1 if kind=='Z' and x>>i&1 else 1);gates+=1
                    t=s
                terms[k]=t
            f=dense(groups,terms)
            # Check every original prefix; include reversed trellis order.
            for d in range(2*m+1):
                for p in product(range(3),repeat=d):
                    T=AffineObserver(groups,terms,reversed(range(m)))
                    for x in p:T.advance(x)
                    assert T.read(p)==T.scale*sum(w for q,w in f.items() if q[:d]==p);masses+=1
            T=AffineObserver(groups,terms);N=T.read(())
            if N:
                p,lo,w,_=walk(2*m,N,N//2,T.read,T.advance)
                assert w==T.scale*f[p] and lo==T.scale*sum(v for q,v in f.items() if q<p);routes+=1
        print('m',m,'PASS',flush=True)
    # High-rank repetition fibre: created by actual logical CNOT fanout.
    m=31;groups=tuple((i,i+m) for i in range(m));t=Term(m,[(1<<j,0) for j in range(1,m)])
    for j in range(1,m):t=t.gate('CNOT',0,j)
    assert len(t.rows)==m-1 and t.value(0)==t.value((1<<m)-1)==1
    T=AffineObserver(groups,[t]); U=BinaryFibre(groups,[[(1,0)]*m,[(0,1)]*m],[1,1]);N=T.read(());assert U.read(())==N
    def read(p):
        v=T.read(p);assert v==U.read(p);return v
    def advance(x):T.advance(x);U.advance(x)
    route=walk(2*m,N,N//2,read,advance);assert T.reads==U.reads==125 and T.width==2
    print('repetition rank',len(t.rows),'double boundary',T.width,'peak',T.peak,'transitions',T.work,'reads',T.reads,flush=True)
    # One parity equation over 31 bits represents 2^30 correlated words.
    t=Term(m,[((1<<m)-1,0)]);T=AffineObserver(groups,[t]);N=T.read(())
    assert N==(1<<(m-1))*6**m
    U=BinaryFibre(groups,[[(1,1)]*m,[(1,-1)]*m],[Q(1,2),Q(1,2)])
    assert U.read(())==4*N
    def read(p):
        v=T.read(p);assert U.read(p)==4*v;return v
    def advance(x):T.advance(x);U.advance(x)
    p,lo,w,_=walk(2*m,N,N//2,read,advance)
    assert T.reads==U.reads==125
    # Independent parity product identity: even-bit sum of local rows.
    r=(1,0,-1);a=[r[p[y]] for x,y in groups];b=[r[p[x]] for x,y in groups]
    assert w==((prod(x+y for x,y in zip(a,b))+prod(x-y for x,y in zip(a,b)))//2)**2
    print('parity rank',len(t.rows),'double boundary',T.width,'peak',T.peak,'transitions',T.work,'reads',T.reads,flush=True)
    try:AffineObserver(groups,[t],cap=0).read(())
    except Refusal:pass
    else:raise AssertionError('cap must refuse')
    print('PASS',gates,'gate amplitudes,',masses,'prefix masses,',routes,'small ticket routes, 250 matched large reads, parity control, cap refusal',flush=True)
if __name__=='__main__':main()
