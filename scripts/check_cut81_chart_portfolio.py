#!/usr/bin/env python3
"""Charged source-derived selector for the existing Cut79/80 observers.
Logical reservations, NOT an ordinary bit clock. Inputs are canonical Terms.
"""
from collections import OrderedDict
from fractions import Fraction as Q
from itertools import product
from math import lcm
from random import Random
from check_cut79_binary_fibre import BinaryFibre, gram
from check_cut80_affine_orientation import Term, PairTrellis, AffineObserver, Refusal, dense
from check_cut73_root_ticket import walk

class Budget:
    def __init__(self,cap): self.left=cap; self.paid={}
    def pay(self,tag,n):
        assert n>=0
        if n>self.left: raise Refusal(tag)
        self.left-=n; self.paid[tag]=self.paid.get(tag,0)+n

def coalesce(terms,B):
    out={}
    for t in terms:
        B.pay('character_quotient',1+t.m+len(t.rows or ()))
        if t.rows is None or not t.c: continue
        p,c=t.phase,t.c
        for a,b in t.rows:
            if p>>(a.bit_length()-1)&1:
                p^=a
                if b:c=-c
        key=t.m,t.rows,p;out[key]=out.get(key,Q(0))+c
    return [Term(m,rows,p,c) for (m,rows,p),c in out.items() if c]

def chart(m,rows):
    # Same pivot/free construction as PNP affine_normal_components.chart.
    piv={a.bit_length()-1:(a,b) for a,b in rows}
    u=sum(b<<i for i,(a,b) in piv.items())
    V=[(1<<j)^sum(((a>>j)&1)<<i for i,(a,b) in piv.items()) for j in range(m) if j not in piv]
    return u,V

def expand(terms,mode):
    f={}
    for t in terms:
        if mode=='primal' or (mode=='hybrid' and t.m-len(t.rows)<=len(t.rows)):
            base,V=chart(t.m,t.rows)
            for bits in product((0,1),repeat=len(V)):
                x=base
                for b,v in zip(bits,V):
                    if b:x^=v
                key=tuple((0,1) if x>>j&1 else (1,0) for j in range(t.m))
                f[key]=f.get(key,Q(0))+t.c*(-1 if (x&t.phase).bit_count()&1 else 1)
        else:
            for bits in product((0,1),repeat=len(t.rows)):
                p,c=t.phase,t.c/(1<<len(t.rows))
                for bit,(a,b) in zip(bits,t.rows):
                    if bit:
                        p^=a
                        if b:c=-c
                key=tuple((1,-1) if p>>j&1 else (1,1) for j in range(t.m))
                f[key]=f.get(key,Q(0))+c
    return [(k,c) for k,c in f.items() if c]

def components(m,terms,B):
    parent=list(range(m))
    def root(i):
        while parent[i]!=i:
            parent[i]=parent[parent[i]];i=parent[i]
        return i
    for t in terms:
        for a,_ in t.rows:
            B.pay('normal_components',m+1)
            J=[j for j in range(m) if a>>j&1]
            for j in J[1:]:parent[root(j)]=root(J[0])
    groups={}
    for i in range(m):groups.setdefault(root(i),[]).append(i)
    return tuple(tuple(g) for g in groups.values())

def restrict(t,J):
    mask=sum(1<<j for j in J)
    def project(a):return sum(((a>>j)&1)<<i for i,j in enumerate(J))
    rows=[]
    for a,b in t.rows:
        if a&mask:
            assert a&mask==a
            rows.append((project(a),b))
    return Term(len(J),rows,project(t.phase))

def trellis_cost(t):
    # Four probes per previous live label, and a conservative number of
    # bitset membership / table bookkeeping logical units per probe.
    r=len(t.suffix[0]);return 4*(r+8)*sum(1<<w for w in [0]+t.width[:-1])

def plan_trellises(terms,order,B):
    out=[];m=len(order)
    for i,a in enumerate(terms):
        for b in terms[i:]:
            r=len(a.rows)+len(b.rows)
            B.pay('syndrome_acquisition',16*(m+1)*(r+1)**2)
            out.append(PairTrellis(a,b,order))
    return out

class LocalTable:
    """Bounded memo of actual signed component Gram values."""
    def __init__(self,t,J,owner):
        self.t=t; self.J=J; self.owner=owner; self.cache=OrderedDict()
    def __getitem__(self,mask):
        key=tuple(mask[j] for j in self.J)
        if key not in self.cache:
            self.cache[key]=self.t.read(key,self.owner)
            if len(self.cache)>4:self.cache.popitem(last=False)
        else:self.cache.move_to_end(key)
        return self.cache[key]

class ComponentObserver(BinaryFibre):
    """Reuse Cut79 zero-aware product consumer, with component-local trellises."""
    def __init__(self,groups,terms,parts,plans):
        m=len(groups); self.d=2*m; self.p=(); self.reads=0;self.divisions=0;self.updates=0
        D=lcm(*(t.c.denominator for t in terms));self.scale=(D*6**m)**2
        self.h=[int(t.c*D) for t in terms]; self.pairs=[(a,b) for a in range(len(terms)) for b in range(a,len(terms))]
        self.local={mask:tuple(tuple(gram(x,y,mask) for y in ((1,0),(0,1))) for x in ((1,0),(0,1))) for mask in product((None,0,1,2),repeat=2)}
        self.work=0;self.peak=1;self.owner={};self.masks=[]
        # Existing BinaryFibre expects two coordinate masks per component.
        # Here the mask is an arbitrary flat tuple; adapt only the local lookup.
        for i,J in enumerate(parts):
            self.masks.append((None,)*(2*len(J)))
            for k,j in enumerate(J):
                for side,coord in enumerate(groups[j]):self.owner[coord]=(i,2*k+side)
        self.tables=[]
        for p in range(len(self.pairs)):
            self.tables.append([FlatLocalTable(plans[i][p],self) for i in range(len(parts))])
        from math import prod
        self.state=[]
        for tab in self.tables:
            vals=[t[mask] for t,mask in zip(tab,self.masks)]
            self.state.append((sum(v==0 for v in vals),prod(v for v in vals if v)))
    def pay(self):self.work+=1

class FlatLocalTable(LocalTable):
    def __init__(self,t,owner):super().__init__(t,range(t.m),owner)
    def __getitem__(self,mask):
        return super().__getitem__(tuple(zip(mask[::2],mask[1::2])))

class Portfolio:
    def __init__(self,groups,terms,cap=10**8,max_terms=256):
        m=len(groups); self.B=Budget(cap);B=self.B
        self.path=();self.reads=0;self.child_reads=0;self.d=2*m
        assert sorted(j for g in groups for j in g)==list(range(2*m)) and all(t.m==m for t in terms)
        B.pay('input',1+m+sum(1+m*(len(t.rows or ())+1) for t in terms))
        terms=coalesce(terms,B);self.terms=terms;R=len(terms);pairs=R*(R+1)//2
        self.estimates={};self.plans={};self.parts=components(m,terms,B)
        if not terms:
            self.route='zero';self.reserved=1+6*m;B.pay('selected_full_route',self.reserved);self.obs=AffineObserver(groups,[]);return
        # Plan expansion counts without constructing the exponential carriers.
        for mode in ('primal','dual','hybrid'):
            B.pay('expansion_preflight',R+1)
            N=sum(1<<(m-len(t.rows) if mode=='primal' else len(t.rows) if mode=='dual' else min(len(t.rows),m-len(t.rows))) for t in terms)
            if N<=max_terms:
                self.estimates[mode]=N*(m+1)**2+N*(N+1)//2*(256*m+8*(1+6*m))+64
        def room(cost):
            # Preserve the cheapest already discovered complete route.
            reserve=min(self.estimates.values(),default=0)
            return cost+reserve<=B.left
        def acquire_cost(n,ts):
            return sum(16*(n+1)*(len(a.rows)+len(b.rows)+1)**2 for i,a in enumerate(ts) for b in ts[i:])
        if len(self.parts)>1:
            # Local ranks cannot exceed local variable counts. Reserve a
            # conservative discovery allowance before constructing anything.
            cost=sum(max(1,R*m*(m+1))+16*(len(J)+1)*(2*len(J)+1)**2*pairs for J in self.parts)
            if room(cost):
                local=[]
                for J in self.parts:
                    B.pay('component_restrict',max(1,R*m*(m+1)))
                    ts=[restrict(t,J) for t in terms]
                    local.append(plan_trellises(ts,range(len(J)),B))
                self.estimates['components']=sum((1+12*len(J))*sum(map(trellis_cost,ts)) for J,ts in zip(self.parts,local))+pairs*(16+8*(1+6*m))+64
                self.plans['components']=local
        # Independent components may be concatenated; natural order can
        # gratuitously keep several independent boundaries live at once.
        orders=[tuple(j for J in self.parts for j in J)] if len(self.parts)>1 else [tuple(range(m)),tuple(reversed(range(m)))]
        for i,order in enumerate(dict.fromkeys(orders)):
            if not room(acquire_cost(m,terms)):continue
            key='trellis:'+str(i);ts=plan_trellises(terms,order,B)
            self.estimates[key]=(1+4*m)*(sum(map(trellis_cost,ts))+8*pairs+4*m+1)+64
            self.plans[key]=(order,ts)
        if not self.estimates:raise Refusal('no admitted chart')
        # Pre-reserve a whole root + 2d reads + d advances; no cost-free fallback.
        self.route=min(self.estimates,key=lambda k:(self.estimates[k],k));self.reserved=self.estimates[self.route]
        B.pay('selected_full_route',self.reserved)
        if self.route in ('primal','dual','hybrid'):
            f=expand(terms,self.route)
            self.obs=BinaryFibre(groups,[k for k,c in f],[c for k,c in f]) if f else AffineObserver(groups,[])
        elif self.route=='components':self.obs=ComponentObserver(groups,terms,self.parts,self.plans[self.route])
        else:
            order,ts=self.plans[self.route]
            # Reuse acquired trellises, not a second uncharged acquisition.
            self.obs=AffineObserver(groups,[],order)
            D=lcm(*(t.c.denominator for t in terms));self.obs.scale=(D*6**m)**2
            self.obs.pairs=[(int(a.c*D)*int(b.c*D)*(1 if i==j else 2),t) for (i,a,j,b),t in zip(((i,a,j,b) for i,a in enumerate(terms) for j,b in enumerate(terms) if i<=j),ts)]
            self.obs.width=max((max(t.width,default=0) for t in ts),default=0);self.obs.cap=self.reserved
        self.plans.clear()

    @property
    def scale(self):return self.obs.scale
    def read(self,p):
        if self.reads>=1+2*self.d:raise Refusal('reserved read count')
        if p!=self.path:
            if p[:-1]!=self.path or len(p)!=len(self.path)+1:raise ValueError('prefix')
            if self.child_reads>=2:raise Refusal('reserved child queries')
            self.child_reads+=1
        self.reads+=1
        return self.obs.read(p)
    def advance(self,x):
        if len(self.path)>=self.d or x not in (0,1,2):raise ValueError('advance')
        self.obs.advance(x);self.path+=(x,);self.child_reads=0


def main():
    rng=Random(81);checks=routes=0;choices={}
    for m in range(1,4):
        G=tuple((i,i+m) for i in range(m))
        for trial in range(6):
            ts=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-2,3),3)) for _ in range(2)]
            f=dense(G,ts)
            for x in range(1<<m):
                assert sum(t.value(x) for t in ts)==sum(t.value(x) for t in coalesce(ts,Budget(10**8)))
            for n in range(2*m+1):
                for p in product(range(3),repeat=n):
                    U=Portfolio(G,ts)
                    for x in p:U.advance(x)
                    assert U.read(p)==U.scale*sum(v for q,v in f.items() if q[:n]==p);checks+=1
            U=Portfolio(G,ts);choices[U.route]=choices.get(U.route,0)+1;N=U.read(())
            if N:
                p,lo,w,_=walk(2*m,N,N//2,U.read,U.advance)
                assert w==U.scale*f[p] and lo==U.scale*sum(v for q,v in f.items() if q<p);routes+=1
        print('small m',m,'PASS',flush=True)
    # Many disjoint logical equalities, deliberately bad natural order.
    m=30;G=tuple((i,i+m) for i in range(m));ts=[Term(m,[((1<<i)|(1<<(i+15)),0) for i in range(15)])]
    U=Portfolio(G,ts);assert U.route=='components';N=U.read(())
    T=AffineObserver(G,ts,[j for i in range(15) for j in (i,i+15)])
    assert T.read(())==N==(1<<15)*6**m
    def read(p):
        a=U.read(p);assert a==T.read(p);return a
    def advance(x):U.advance(x);T.advance(x)
    walk(2*m,N,N//2,read,advance)
    print('disjoint:',U.route,'plans',U.estimates,'paid',U.B.paid,'local probes',U.obs.work,'global probes',T.work,'reads',U.obs.reads,flush=True)
    # Connected chain with middle bits constrained by neighbouring free bits.
    m=31;G=tuple((i,i+m) for i in range(m));ts=[Term(m,[(7<<(2*i),0) for i in range(15)])]
    U=Portfolio(G,ts);assert U.route.startswith('trellis');assert len(U.parts)==1;N=U.read(())
    assert N==(1<<16)*6**m
    def exact(p):
        r=(1,0,-1);masks=[tuple(p[j] if j<len(p) else None for j in g) for g in G]
        def K(j,b,c):
            return sum(r[x if b else y]*r[x if c else y] for x,y in product(range(3),repeat=2) if all(a is None or a==z for a,z in zip(masks[j],(x,y))))
        z={(b,c):K(0,b,c) for b,c in product((0,1),repeat=2)}
        for i in range(15):
            z={(b,c):K(2*i+2,b,c)*sum(v*K(2*i+1,a^b,d^c) for (a,d),v in z.items()) for b,c in product((0,1),repeat=2)}
        return sum(z.values())
    def read(p):
        a=U.read(p);assert a==exact(p);return a
    walk(2*m,N,N//2,read,U.advance)
    print('connected:',U.route,'plans',U.estimates,'paid',U.B.paid,'width',U.obs.width,'probes',U.obs.work,'reads',U.obs.reads,flush=True)
    # Mixed rank/nullity: only the hybrid product expansion is small.
    m=30;G=tuple((i,i+m) for i in range(m));ts=[Term(m),Term(m,[(1<<j,0) for j in range(m)],0,Q(-1,2))]
    U=Portfolio(G,ts);assert 'hybrid' in U.estimates and 'primal' not in U.estimates and 'dual' not in U.estimates
    print('mixed:',U.route,'plans',U.estimates,'paid',U.B.paid,flush=True)
    # Under a tight budget, optional planning must preserve hybrid route.
    V=Portfolio(G,ts,cap=U.estimates['hybrid']+5000);assert V.route=='hybrid'
    N=V.read(());T=BinaryFibre(G,[[(1,1)]*m,[(1,0)]*m],[1,Q(-1,2)]);assert T.read(())==N
    def read(p):
        a=V.read(p);assert a==T.read(p);return a
    def advance(x):V.advance(x);T.advance(x)
    walk(2*m,N,N//2,read,advance)
    print('tight hybrid:',V.B.paid,'reads',V.obs.reads,flush=True)
    # Explicit cross-term component control: different affine supports,
    # signed rational coefficients, different character masks.
    m=4;G=((0,4),(1,5),(2,6),(3,7));ts=[Term(m,[(3,0),(12,1)],5,Q(2,3)),Term(m,[(3,1)],10,Q(-3,5))]
    B=Budget(10**8);parts=components(m,ts,B);assert len(parts)==2
    plans=[plan_trellises([restrict(t,J) for t in ts],range(len(J)),B) for J in parts]
    T=AffineObserver(G,ts);U=ComponentObserver(G,ts,parts,plans);N=U.read(());assert T.read(())==N
    def read(p):
        a=U.read(p);assert a==T.read(p);return a
    def advance(x):U.advance(x);T.advance(x)
    walk(2*m,N,N//2,read,advance)
    f=dense(G,ts);cross=0
    for n in range(2*m+1):
        for p in product(range(3),repeat=n):
            U=ComponentObserver(G,ts,parts,plans)
            for x in p:U.advance(x)
            assert U.read(p)==U.scale*sum(v for q,v in f.items() if q[:n]==p);cross+=1
    print('signed cross-component prefixes:',cross,flush=True)
    # Exact quotient sign: same affine fibre, phase differs by a normal.
    t=Term(3,[(3,1)],4,Q(2,3));s=Term(3,[(3,1)],7,Q(2,3))
    assert not coalesce([t,s],Budget(1000))
    try:Portfolio(G,ts,cap=0)
    except Refusal:pass
    else:raise AssertionError('cap must refuse')
    print('PASS',checks,'prefixes',routes,'routes; choices',choices,flush=True)
if __name__=='__main__':main()
