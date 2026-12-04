#!/usr/bin/env python3
"""Actual Cut77 active gate + Cut80 affine outside + Cut79 mass observer.
Exact real rational amplitudes; logical budgets, not ordinary bit clock.
"""
from fractions import Fraction as Q
from itertools import product
from collections import OrderedDict
from math import prod,lcm
from random import Random
from check_cut77_dynamic_active import Dynamic,sites,inv,V,W
from check_cut80_affine_orientation import Term,canon,parity,PairTrellis,Refusal
from check_cut81_chart_portfolio import Budget
from check_cut82_guarded_orientation import cofaces
from check_cut83_mixing import mul,transpose,eye,add,scale,embedding,restrict_physical,zero
from check_cut79_binary_fibre import BinaryFibre,gram
from check_cut73_root_ticket import walk

def sign(x):return -1 if parity(x) else 1

def slice_bit(t,j,b):
    def cut(x):return (x&((1<<j)-1))|((x>>(j+1))<<j)
    return Term(t.m-1,[(cut(a),v^(b*(a>>j&1))) for a,v in t.rows],cut(t.phase),t.c*sign((t.phase>>j&1)*b))

def normal(t):
    p,c=t.phase,t.c
    for a,b in t.rows:
        if p>>(a.bit_length()-1)&1:p^=a;c*=(-1 if b else 1)
    return (t.m,t.rows,p),c

def overlap(a,b):
    rows=canon(a.rows+b.rows)
    if rows is None:return Q(0)
    key,c=normal(Term(a.m,rows,a.phase^b.phase,a.c*b.c))
    return c*(1<<(a.m-len(rows))) if key[2]==0 else Q(0)

def encoded(e):return all((a,b) in ((0,1),(1,0)) for a,b in zip(e[::2],e[1::2]))

def physical(v,k):
    return {x:sum(w*prod(inv(b,c) for b,c in zip(e,x)) for e,w in v.items()) for x in sites(2*k)}

class State:
    def __init__(self,m,active,terms,B,cap=256):
        self.m=m;self.active=tuple(active);self.outside=tuple(j for j in range(m) if j not in active)
        D={}
        for t,v in terms:
            if t.rows is None or not t.c:continue
            assert t.m==len(self.outside)
            B.pay('residual_merge',1+t.m+len(t.rows)+len(v))
            key,c=normal(t);z=D.setdefault(key,{})
            for e,w in v.items():
                assert len(e)==2*len(active)
                z[e]=z.get(e,Q(0))+c*w
                if not z[e]:del z[e]
            if not z:del D[key]
            if len(D)>cap:raise Refusal('active live term cap')
        self.terms=[(Term(n,rows,p),v) for (n,rows,p),v in D.items()]
    @classmethod
    def start(cls,m,ts,B):return cls(m,(),[(t,{():Q(1)}) for t in ts],B)
    def open(self,j,B,max_active=2,cap=256):
        if j in self.active:return self
        if len(self.active)>=max_active:raise Refusal('active pair cap')
        i=self.outside.index(j);B.pay('open_pair',sum(2*(t.m+len(t.rows)+len(v)+1) for t,v in self.terms))
        return State(self.m,self.active+(j,),[(slice_bit(t,i,b),{e+(b,1-b):w for e,w in v.items()}) for t,v in self.terms for b in (0,1)],B,cap)
    def gate(self,axes,A,B,max_active=2,cap=256):
        axes=tuple(axes);assert axes and len(set(axes))==len(axes) and all(0<=j<self.m for j in axes)
        n=9**len(axes);assert len(A)==n and all(len(r)==n for r in A)
        S=self
        for j in axes:S=S.open(j,B,max_active,cap)
        es=tuple(sites(2*len(axes)));idx={e:i for i,e in enumerate(es)}
        B.pay('physical_to_spectral',2*n**3+n*n*(2*len(axes)+1))
        F=tuple(tuple(prod(V[b][c] for b,c in zip(e,x)) for x in es) for e in es)
        E=tuple(tuple(prod(inv(b,c) for b,c in zip(e,x)) for e in es) for x in es)
        G=mul(mul(F,A),E)
        js=[2*S.active.index(j)+a for j in axes for a in (0,1)]
        out=[];d=2*len(S.active);modes=tuple(sites(d))
        B.pay('active_gate',len(S.terms)*len(modes)*n*(d+1))
        for t,v in S.terms:
            # The existing dynamic active gate, with its outside shell
            # fixed to zero because affine outside ownership stays external.
            D=Dynamic.__new__(Dynamic);D.d=d;D.active=list(range(d));D.peak_terms=1
            D.terms=[({}, {(0,e):v.get(e,Q(0)) for e in modes})]
            D.gate(js,lambda a,b:G[idx[a]][idx[b]])
            z={e:w for p,u in D.terms for (s,e),w in u.items() if w}
            out.append((t,z))
        return State(self.m,S.active,out,B,cap)
    def multiplier(self,h,B,cap=256):
        # Every unopened encoded pair still contributes exactly shell 1.
        r=len(self.outside);d=2*len(self.active);out=[]
        B.pay('residual_shell_multiplier',sum(len(v)*(d+1) for t,v in self.terms))
        for t,v in self.terms:
            D=Dynamic.__new__(Dynamic);D.d=d;D.active=list(range(d));D.peak_terms=1
            D.terms=[({}, {(0,e):w for e,w in v.items()})]
            D.multiplier(lambda s:Q(h(r+s)))
            out.append((t,{e:w for p,u in D.terms for (s,e),w in u.items() if w}))
        return State(self.m,self.active,out,B,cap)
    def leakage_mass(self,B):
        # Orthogonal path inverse rows, with original norms. Outside
        # affine overlap is the sum over every identical outside word.
        z=Q(0);r=len(self.outside)
        for i,(a,v) in enumerate(self.terms):
            for j,(b,w) in enumerate(self.terms[i:],i):
                B.pay('leakage_gram',(r+1)**3+len(v)*(2*len(self.active)+1))
                z+=(1 if i==j else 2)*overlap(a,b)*sum(x*w.get(e,0)*prod(Q(W[c],6) for c in e) for e,x in v.items() if not encoded(e))
        assert z>=0
        return z/6**r
    def close(self,B,max_terms=256):
        mass=self.leakage_mass(B)
        if mass:return None,mass
        def lift(x):return sum(((x>>i)&1)<<j for i,j in enumerate(self.outside))
        out=[]
        for t,v in self.terms:
            B.pay('encoded_close',(self.m+1)**2*len(v))
            for e,w in v.items():
                if encoded(e):
                    rows=[(lift(a),b) for a,b in t.rows]+[(1<<j,e[2*i]) for i,j in enumerate(self.active)]
                    out.append(Term(self.m,rows,lift(t.phase),w))
        out=cofaces(out,B)
        if len(out)>max_terms:raise Refusal('close term cap')
        return out,Q(0)

class Cache:
    def __init__(self,f):self.f=f;self.cache=OrderedDict()
    def __getitem__(self,key):
        if key not in self.cache:
            self.cache[key]=self.f(key)
            if len(self.cache)>4:self.cache.popitem(last=False)
        else:self.cache.move_to_end(key)
        return self.cache[key]

class ResidualObserver(BinaryFibre):
    def __init__(self,S,groups,B):
        assert sorted(j for g in groups for j in g)==list(range(2*S.m))
        self.d=2*S.m;self.p=();self.reads=self.updates=self.divisions=0;self.B=B;self.peak=1;self.work=0
        k=len(S.active);r=len(S.outside);es=tuple(sites(2*k))
        B.pay('active_inverse',len(S.terms)*len(es)**2*(2*k+1))
        fs=[physical(v,k) for _,v in S.terms];D=lcm(*(x.denominator for f in fs for x in f.values()))
        fs=[{x:int(w*D) for x,w in f.items()} for f in fs];self.scale=(D*6**r)**2
        self.h=[1]*len(fs);self.pairs=[(a,b) for a in range(len(fs)) for b in range(a,len(fs))]
        self.owner={};self.masks=[]
        for i,J in enumerate((S.active,S.outside)):
            self.masks.append((None,)*(2*len(J)))
            for j,b in enumerate(J):
                for a,x in enumerate(groups[b]):self.owner[x]=(i,2*j+a)
        e=((1,0),(0,1));self.local={p:tuple(tuple(gram(a,b,p) for b in e) for a in e) for p in product((None,0,1,2),repeat=2)}
        self.tables=[]
        for a,b in self.pairs:
            t,u=S.terms[a][0],S.terms[b][0];rank=len(t.rows)+len(u.rows)
            B.pay('outside_trellis',16*(r+1)*(rank+1)**2)
            T=PairTrellis(t,u,range(r))
            def active(mask,a=a,b=b):
                B.pay('active_gram',len(es)*(2*k+1))
                return sum(fs[a][x]*fs[b][x] for x in es if all(c is None or c==y for c,y in zip(mask,x)))
            def outside(mask,T=T):return T.read(tuple(zip(mask[::2],mask[1::2])),self)
            self.tables.append([Cache(active),Cache(outside)])
        self.state=[]
        for tab in self.tables:
            vals=[t[p] for t,p in zip(tab,self.masks)]
            self.state.append((sum(v==0 for v in vals),prod(v for v in vals if v)))
    def pay(self):self.B.pay('outside_transition',1);self.work+=1
    def candidate(self,x):
        self.B.pay('product_update',1+8*len(self.pairs));return super().candidate(x)
    def mass(self,state):
        self.B.pay('mass_readout',1+4*len(self.pairs));return super().mass(state)

def dense_original(m,groups,ts):
    r=(1,0,-1);return {p:sum(sum(t.value(b) for t in ts)*prod(r[p[g[0] if b>>j&1 else g[1]]] for j,g in enumerate(groups)) for b in range(1<<m))/6**m for p in sites(2*m)}
def dense_gate(f,groups,axes,A):
    coords=[c for j in axes for c in groups[j]];es=tuple(sites(len(coords)));idx={e:i for i,e in enumerate(es)}
    def source(p,e):
        q=list(p)
        for j,c in zip(coords,e):q[j]=c
        return tuple(q)
    return {p:sum(A[idx[tuple(p[j] for j in coords)]][i]*f[source(p,e)] for i,e in enumerate(es)) for p in f}
def reflection():
    E=embedding(1);u=tuple((row[0]-row[1]+Q(i==4),) for i,row in enumerate(E));return add(eye(9),scale(mul(u,transpose(u)),-2/mul(transpose(u),u)[0][0]))
def main():
    B=Budget(10**9);A=reflection();G,L=restrict_physical(A,embedding(1),B);assert not zero(L) and mul(A,A)==eye(9)
    # All-subspace leakage, but the actual superposition is safe.
    S=State.start(2,[Term(2)],B).gate([0],A,B);ts,mass=S.close(B);assert mass==0 and ts is not None and all(sum(t.value(x) for t in ts)==1 for x in range(4))
    # Distinct outside affine keys can cancel a nonzero leakage column.
    ts=[Term(2,[(1,0)]),Term(2,[(1,1),(2,0)]),Term(2,[(1,1),(2,1)])]
    S=State.start(2,ts,B).gate([0],A,B)
    assert len(S.terms)==3 and all(any(not encoded(e) for e in v) for t,v in S.terms)
    out,mass=S.close(B);assert mass==0 and all(sum(t.value(x) for t in out)==1 for x in range(4))
    # Marginal cancellation is NOT conditional cancellation.
    t=Term(2,[(3,0)]);S=State.start(2,[t],B).gate([0],A,B);ts,mass=S.close(B);assert ts is None and mass>0
    print('conditional leakage mass',mass,flush=True)
    rng=Random(84);checks=routes=closes=overlaps=0
    for m in range(1,7):
        for _ in range(50):
            a,b=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-3,4),5)) for _ in range(2)]
            if a.rows is None or b.rows is None:continue
            assert overlap(a,b)==sum(a.value(x)*b.value(x) for x in range(1<<m));overlaps+=1
    for m in (1,2):
        groups=tuple((i,i+m) for i in range(m))
        for trial in range(6):
            ts=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-2,3),3)) for _ in range(2)]
            S=State.start(m,ts,B);f=dense_original(m,groups,ts)
            seq=list(range(m));rng.shuffle(seq)
            for j in seq:S=S.gate([j],A,B);f=dense_gate(f,groups,[j],A)
            for n in range(2*m+1):
                for p in sites(n):
                    T=ResidualObserver(S,groups,B)
                    for x in p:T.advance(x)
                    assert Q(T.read(p),T.scale)==sum(v*v for q,v in f.items() if q[:n]==p);checks+=1
            T=ResidualObserver(S,groups,B);N=T.read(())
            if N:
                p,lo,w,_=walk(2*m,N,N//2,T.read,T.advance)
                assert Q(w,T.scale)==f[p]**2 and Q(lo,T.scale)==sum(v*v for q,v in f.items() if q<p);routes+=1
            for j in reversed(seq):S=S.gate([j],A,B)
            out,mass=S.close(B);assert mass==0 and all(sum(t.value(x) for t in out)==sum(t.value(x) for t in ts) for x in range(1<<m));closes+=1
    # Deep correlated source: outside remains affine, no 3^62 grid.
    m=31;groups=tuple((i,i+m) for i in range(m));t=Term(m,[(3,0)],4,Q(2,3));S=State.start(m,[t],B).gate([0],A,B)
    out,mass=S.close(B);assert out is None and mass>0
    T=ResidualObserver(S,groups,B);E=embedding(1);AE=mul(A,E);es=tuple(sites(2));r=(1,0,-1)
    def exact(p):
        masks=[tuple(p[j] if j<len(p) else None for j in g) for g in groups]
        def local(mask):return [x for x in es if all(c is None or c==a for c,a in zip(mask,x))]
        z=sum(sum(AE[es.index(x)][b]*Q(r[y[1-b]],6) for b in (0,1))**2 for x,y in product(local(masks[0]),local(masks[1])))
        for j in range(2,m):z*=sum(Q(r[y]+(-1 if j==2 else 1)*r[x],6)**2 for x,y in local(masks[j]))
        return z*Q(2,3)**2
    N=T.read(());assert Q(N,T.scale)==exact(())
    def read(p):
        z=T.read(p);assert Q(z,T.scale)==exact(p);return z
    p,lo,w,_=walk(2*m,N,N//2,read,T.advance);assert T.reads==125 and Q(w,T.scale)==exact(p)
    # Actual global shell action after leakage, with unopened shell offset.
    h=lambda s:Q((-1)**s,s+1)
    U=S.multiplier(h,B);J=ResidualObserver(U,groups,B)
    # Independent local matrix in the literal physical path basis.
    F=tuple(tuple(prod(V[b][c] for b,c in zip(e,x)) for x in es) for e in es)
    I=tuple(tuple(prod(inv(b,c) for b,c in zip(e,x)) for e in es) for x in es)
    H=tuple(tuple(Q(i==j)*h(m-1+sum((0,1,3)[b] for b in e)) for j in range(9)) for i,e in enumerate(es))
    AE=mul(mul(mul(I,H),F),AE)
    N=J.read(());assert Q(N,J.scale)==exact(())
    def read2(p):
        z=J.read(p);assert Q(z,J.scale)==exact(p);return z
    p,lo,w,_=walk(2*m,N,N//2,read2,J.advance);assert J.reads==125 and Q(w,J.scale)==exact(p)
    out,mass=U.multiplier(lambda s:1/h(s),B).gate([0],A,B).close(B);assert mass==0 and len(out)==1 and (out[0].rows,out[0].phase,out[0].c)==(t.rows,t.phase,t.c)
    try:S.gate([1],A,B,max_active=1)
    except Refusal:pass
    else:raise AssertionError('active cap')
    try:S.close(Budget(0))
    except Refusal:pass
    else:raise AssertionError('budget')
    print('PASS',checks,'prefixes',overlaps,'signed overlaps',routes,'tickets',closes,'inverse closes; depth62',T.reads+J.reads,'reads,',len(S.terms),'outside terms,',len(S.active),'active pairs; remaining logical budget',B.left,flush=True)
if __name__=='__main__':main()
