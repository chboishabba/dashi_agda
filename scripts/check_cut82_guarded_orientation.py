#!/usr/bin/env python3
"""Guarded affine transport on the existing Cut80/81 carrier, with consumer cut.
Logical reservations, not an ordinary bit clock. Signed permutations only.
"""
from itertools import product, combinations
from fractions import Fraction as Q
from math import prod
from random import Random
from check_cut80_affine_orientation import Term, canon, parity, dense, Refusal
from check_cut81_chart_portfolio import Budget, chart, coalesce, Portfolio
from check_cut79_binary_fibre import BinaryFibre, gram
from check_cut73_root_ticket import walk

class Gate:
    def __init__(self, axes, table):
        self.axes=tuple(axes); self.table=tuple(table); n=1<<len(axes)
        assert len(set(axes))==len(axes) and len(table)==n
        assert sorted(y for y,s in table)==list(range(n)) and all(s in (0,1) for y,s in table)
    def local(self,x):return sum(((x>>j)&1)<<i for i,j in enumerate(self.axes))
    def act(self,x):
        u=self.local(x);y,s=self.table[u]
        return x^sum((((u^y)>>i)&1)<<j for i,j in enumerate(self.axes)),s

def guarded(t,g,B,stats):
    if t.rows is None or not t.c:return []
    m=t.m;k=len(g.axes);assert all(0<=j<m for j in g.axes)
    B.pay('local_image', (m+1)**3+ (1<<k)*(k+1)**2)
    u,V=chart(m,t.rows); a=g.local(u)
    # Independent projected directions, retaining original source lifts.
    P={0:0}; basis=[]
    for v in V:
        z=g.local(v)
        if z not in P:
            P.update({w^z:x^v for w,x in list(P.items())});basis.append((z,v))
    f,s=g.table[a]; A={0:(f,s)}
    for z,v in basis:
        y,b=g.table[a^z]
        A.update({w^z:(q^y^f,c^b^s) for w,(q,c) in list(A.items())})
    if any(g.table[a^z]!=v for z,v in A.items()):
        # Split one genuinely variable local bit; both cosets retained.
        j=next(j for j in g.axes if any(v>>j&1 for v in V))
        stats['splits']+=1
        return sum((guarded(Term(m,t.rows+((1<<j,b),),t.phase,t.c),g,B,stats) for b in (0,1)),[])
    # The output and sign are affine on the actual source projection.
    y,s=g.act(u); W=[]; phase_rows=[]
    for v in V:
        z,b=g.act(u^v);w=z^y;W.append(w)
        phase_rows.append((w,parity(t.phase&v)^b^s))
    N=canon((v,0) for v in W);assert len(N)==len(V)
    _,normals=chart(m,N)
    rows=tuple((v,parity(v&y)) for v in normals)
    p,_=chart(m,canon(phase_rows))
    c=t.c*(-1 if parity(t.phase&u)^s^parity(p&y) else 1)
    stats['pieces']+=1
    return [Term(m,rows,p,c)]

def cofaces(terms,B):
    """Signed parallel sibling merge, PNP simplify with character extension."""
    terms=coalesce(terms,B)
    while True:
        for i,j in combinations(range(len(terms)),2):
            a,b=terms[i],terms[j];B.pay('coface',1+a.m+len(a.rows)+len(b.rows))
            if a.m!=b.m or a.phase!=b.phase or abs(a.c)!=abs(b.c):continue
            if tuple(u for u,v in a.rows)!=tuple(u for u,v in b.rows) or a.rows==b.rows:continue
            h=next(i for i,(u,v) in enumerate(a.rows) if v!=b.rows[i][1]);n,e=a.rows[h]
            rows=tuple((u^n,v^e) if v!=b.rows[k][1] else (u,v) for k,(u,v) in enumerate(a.rows) if k!=h)
            p,c=a.phase,a.c
            if a.c!=b.c:p^=n;c*=(-1 if e else 1)
            terms=coalesce([t for k,t in enumerate(terms) if k not in (i,j)]+[Term(a.m,rows,p,c)],B)
            break
        else:return terms

def apply(terms,g,B,max_terms=256):
    stats={'splits':0,'pieces':0};out=[]
    for t in terms:out.extend(guarded(t,g,B,stats))
    out=cofaces(out,B)
    if len(out)>max_terms:raise Refusal('retained term cap')
    return out,stats

def invariant(g,allowed,B):
    """Exact G^T K G=K for Cartesian family of physical masks on gate axes."""
    n=len(g.table);k=len(g.axes);e=((1,0),(0,1))
    B.pay('consumer_gram',prod(len(allowed[j]) for j in g.axes)*n*n*(k+1)*20)
    for masks in product(*(allowed[j] for j in g.axes)):
        K=[[[gram(a,b,p) for b in e] for a in e] for p in masks]
        def val(x,y):return prod(M[x>>i&1][y>>i&1] for i,M in enumerate(K))
        for x,y in product(range(n),repeat=2):
            u,s=g.table[x];v,t=g.table[y]
            if val(x,y)!=(-1 if s^t else 1)*val(u,v):return False
    return True

def consumer_cut(gates,allowed,B):
    """Diagonal signed-permutation suffix or disjoint retained suffix only."""
    assert all(allowed)
    B.pay('diagonal_consumer',20*sum(map(len,allowed)))
    diagonal=all(gram((1,0),(0,1),mask)==0 for masks in allowed for mask in masks)
    keep=[];removed=[];live=set()
    for i in reversed(range(len(gates))):
        g=gates[i]
        # Signed permutations preserve diagonal quadratic observables under
        # conjugation, so phase-only gates can be removed through that suffix.
        phase_only=all(x==y for x,(y,s) in enumerate(g.table))
        scalar_phase=phase_only and len({s for y,s in g.table})==1
        if scalar_phase or (diagonal and phase_only) or (live.isdisjoint(g.axes) and invariant(g,allowed,B)):removed.append(i)
        else:keep.append(g);live.update(g.axes)
    return list(reversed(keep)),tuple(reversed(removed))

def toffoli(axes):return Gate(axes,[(x^((x&3==3)*4),0) for x in range(8)])
def ccz(axes):return Gate(axes,[(x,int(x==7)) for x in range(8)])

def main():
    rng=Random(82);checks=0;prefixes=0;splits=0
    for m in range(3,7):
        for _ in range(24):
            ts=[Term(m,[(rng.randrange(1<<m),rng.randrange(2)) for _ in range(rng.randrange(m+1))],rng.randrange(1<<m),Q(rng.randrange(-3,4),5)) for _ in range(2)]
            truth=[sum(t.value(x) for t in ts) for x in range(1<<m)]
            for j in range(5):
                axes=rng.sample(range(m),3);g=(toffoli if j%2 else ccz)(axes);z=[Q(0)]*(1<<m)
                for x,v in enumerate(truth):y,s=g.act(x);z[y]=(-1 if s else 1)*v
                ts,stat=apply(ts,g,Budget(10**8));splits+=stat['splits'];truth=z
                assert all(sum(t.value(x) for t in ts)==v for x,v in enumerate(truth));checks+=len(truth)
            if m==3:
                G=((0,3),(1,4),(2,5));f=dense(G,ts)
                for n in range(7):
                    for p in product(range(3),repeat=n):
                        T=Portfolio(G,ts)
                        for x in p:T.advance(x)
                        assert T.read(p)==T.scale*sum(v for q,v in f.items() if q[:n]==p);prefixes+=1
    # Full non-affine graph and exact reverse close; 31 bits, 62 physical axes.
    m=31;G=tuple((i,i+m) for i in range(m));g=toffoli((0,1,2));t=Term(m,[(4,0)])
    ts,stat=apply([t],g,Budget(10**8));assert len(ts)==2 and stat['splits']==1
    back,_=apply(ts,g,Budget(10**8));assert len(back)==1 and back[0].rows==t.rows and back[0].phase==0 and back[0].c==1
    correlated=Term(m,[(3,0),(4,0)]);out,stat=apply([correlated],g,Budget(10**8));assert len(out)==1 and stat['splits']==0
    T=Portfolio(G,ts);f=[]
    for x,y in product((0,1),repeat=2):f.append([(0,1) if b else (1,0) for b in (x,y,x*y)]+[(1,1)]*(m-3))
    U=BinaryFibre(G,f,[1]*4);N=T.read(());assert Q(N,T.scale)==Q(U.read(()),U.scale)
    def read(p):
        a=T.read(p);assert Q(a,T.scale)==Q(U.read(p),U.scale);return a
    def advance(x):T.advance(x);U.advance(x)
    walk(2*m,N,N//2,read,advance);assert T.reads==U.reads==125
    print('large: split 2, reverse 1, affine correlated 1; route',T.route,'reads',T.reads,flush=True)
    # Phase gates invisible when each pair has at most one physical pin.
    m=3;G=((0,3),(1,4),(2,5));t=Term(m);g=ccz((0,1,2));allowed=[[(None,None)]+[(x,None) for x in range(3)] for _ in range(m)]
    keep,removed=consumer_cut([g],allowed,Budget(10**8));assert not keep and removed==(0,)
    full=[list(product((None,0,1,2),repeat=2)) for _ in range(m)]
    assert consumer_cut([g],full,Budget(10**8))[1]==()
    ts,_=apply([t],g,Budget(10**8));a,b=dense(G,[t]),dense(G,ts);demand_checks=0
    for masks in product(*allowed):
        def val(f):return sum(v for p,v in f.items() if all(c is None or c==p[j] for group,mask in zip(G,masks) for j,c in zip(group,mask)))
        assert val(a)==val(b);demand_checks+=1
    assert any(a[p]!=b[p] for p in a)
    # A diagonal consumer stays diagonal under overlapping signed permutations.
    h=toffoli((0,1,2));assert consumer_cut([g,h],full,Budget(10**8))[1]==()
    keep,removed=consumer_cut([g,h],allowed,Budget(10**8));assert removed==(0,) and keep==[h]
    after,_=apply(ts,h,Budget(10**8));plain,_=apply([t],h,Budget(10**8))
    a,b=dense(G,after),dense(G,plain)
    for masks in product(*allowed):
        assert val(a)==val(b);demand_checks+=1
    # A gate on a wholly unobserved pair is invisible even with correlations.
    G2=((0,2),(1,3));q=Term(2,[(3,0)]);x=Gate((1,),[(1,0),(0,0)])
    masks2=[list(product((None,0,1,2),repeat=2)),[(None,None)]]
    assert consumer_cut([x],masks2,Budget(10**8))[1]==(0,)
    after,_=apply([q],x,Budget(10**8));a,b=dense(G2,[q]),dense(G2,after)
    for mask in masks2[0]:
        def marginal(f):return sum(v for p,v in f.items() if all(c is None or c==p[j] for j,c in zip(G2[0],mask)))
        assert marginal(a)==marginal(b);demand_checks+=1
    try:apply([t],g,Budget(0))
    except Refusal:pass
    else:raise AssertionError('cap must refuse')
    try:apply([Term(3,[(4,0)])],toffoli((0,1,2)),Budget(10**8),max_terms=1)
    except Refusal:pass
    else:raise AssertionError('term cap must refuse')
    print('PASS',checks,'gate amplitudes;',prefixes,'physical prefixes;',splits,'splits;',demand_checks,'consumer masks; 125 large matched reads; refusal controls',flush=True)
if __name__=='__main__':main()
