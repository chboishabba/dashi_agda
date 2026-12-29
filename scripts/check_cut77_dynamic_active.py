#!/usr/bin/env python3
"""Exact spectral active-set rechart and closing, independent reference."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from random import Random
from math import prod

E=(0,1,3)
V=((1,1,1),(1,0,-1),(1,-2,1)); W=(2,3,1)

def inv(j,x): return Q(W[j]*V[j][x],6)
def sites(k): return product(range(3),repeat=k)
def shells(r): return (0,) if not r else tuple(s for s in range(3*r+1) if s!=3*r-1)
def shell(p): return sum(E[j] for j in p)

def support_shells(p):
    """Exact attainable shells of the nonzero product support, not ambient."""
    support={0}
    for v in p.values():
        support={s+E[b] for s in support for b in range(3) if v[b]}
    return support


def rank_one(rows):
    """Complete a partially observed rational matrix with rank <=1.
    Rows have <=3 entries. Nonzero rows determine zero columns and ratios.
    Returns (row coefficients, column factors) or None; no divisions by zero.
    """
    live={i:row for i,row in rows.items() if any(row.values())}
    forced_zero={j for row in live.values() for j,v in row.items() if not v}
    edges=defaultdict(list); nz=set()
    for row in live.values():
        entries=[(j,v) for j,v in row.items() if v]
        j,v=entries[0]
        for l,w in entries:
            nz.add(l)
            edges[j].append((l,w/v)); edges[l].append((j,v/w))
    if nz & forced_zero: return None
    c={}
    for root in sorted(nz):
        if root in c: continue
        c[root]=Q(1); todo=[root]
        while todo:
            j=todo.pop()
            for l,ratio in edges[j]:
                val=c[j]*ratio
                if l in c:
                    if c[l]!=val: return None
                else: c[l]=val; todo.append(l)
    v=tuple(c.get(j,Q(0)) for j in range(3)); u={}
    for i,row in rows.items():
        u[i]=next((w/v[j] for j,w in row.items() if w),Q(0))
        if any(u[i]*v[j]!=w for j,w in row.items()): return None
    return u,v

class Dynamic:
    def __init__(self,fs):
        self.d=len(fs[0]); self.active=[]
        self.terms=[({j:tuple(map(Q,v)) for j,v in enumerate(f)}, {(s,()):Q(1) for s in shells(self.d)}) for f in fs]
        self.peak_active=0; self.peak_terms=len(fs); self.closes=[0,0]
        self.merge()
    def merge(self):
        by={}
        for p,u in self.terms:
            if not any(u.values()): continue
            scale=Q(1); norm={}
            for j,v in p.items():
                pivot=next((x for x in v if x),None)
                if pivot is None: break
                scale*=pivot; norm[j]=tuple(x/pivot for x in v)
            else:
                key=tuple(sorted(norm.items()))
                if key not in by: by[key]=defaultdict(Q)
                for x,w in u.items(): by[key][x]+=scale*w
        self.terms=[(dict(key),dict(u)) for key,u in by.items() if any(u.values())]
        self.peak_terms=max(self.peak_terms,len(self.terms))
    def open(self,j):
        assert j not in self.active
        r=self.d-len(self.active)-1
        out=[]
        for p,u in self.terms:
            v=p[j]; q={a:b for a,b in p.items() if a!=j}
            z={(s,x+(b,)):u[s+E[b],x]*v[b] for s in shells(r) for x in sites(len(self.active)) for b in range(3)}
            out.append((q,z))
        self.active.append(j); self.terms=out; self.peak_active=max(self.peak_active,len(self.active)); self.merge()
    def close(self,j,try_one=True,support_aware=True):
        a=self.active.index(j); k=len(self.active); r=self.d-k; out=[]
        for p,u in self.terms:
            rows=defaultdict(dict)
            support=support_shells(p) if support_aware else shells(r)
            for s in support:
                for x in sites(k):
                    b=x[a]; y=x[:a]+x[a+1:]
                    rows[s+E[b],y][b]=u[s,x]
            fac=rank_one(rows) if try_one else None
            if fac is not None:
                z,v=fac
                z={(s,y):z.get((s,y),Q(0)) for s in shells(r+1) for y in sites(k-1)}
                out.append((p|{j:v},z)); self.closes[0]+=1
            else:
                self.closes[1]+=1
                for b in range(3):
                    z={(s,y):rows.get((s,y),{}).get(b,Q(0)) for s in shells(r+1) for y in sites(k-1)}
                    out.append((p|{j:tuple(Q(l==b) for l in range(3))},z))
        self.active.pop(a); self.terms=out; self.merge()
    def multiplier(self,h):
        self.terms=[(p,{(s,x):w*h(s+shell(x)) for (s,x),w in u.items()}) for p,u in self.terms]; self.merge()
    def gate(self,js,G):
        assert all(j in self.active for j in js)
        idx=[self.active.index(j) for j in js]; r=self.d-len(self.active); n=len(js)
        def upd(x,y):
            x=list(x)
            for a,b in zip(idx,y): x[a]=b
            return tuple(x)
        self.terms=[(p,{(s,x):sum(G(tuple(x[i] for i in idx),y)*u[s,upd(x,y)] for y in sites(n)) for s in shells(r) for x in sites(len(self.active))}) for p,u in self.terms]; self.merge()
    def value(self,x):
        a=tuple(x[j] for j in self.active); s=shell(tuple(x[j] for j in range(self.d) if j not in self.active))
        ans=Q(0)
        for p,u in self.terms:
            w=u[s,a]
            for j,v in p.items(): w*=v[x[j]]
            ans+=w
        return ans

    def observer_inputs(self):
        """Physical-factor/active-block inputs of existing ActiveOnline.
        Both internal orders are sorted original axes, not opening order.
        Unreachable padded shells have arbitrary zero entries.
        """
        a=sorted(self.active); p=[j for j in range(self.d) if j not in a]
        k,r=len(a),len(p); fs=[]; blocks={}
        order=[('a',a.index(j)) if j in a else ('p',p.index(j)) for j in range(self.d)]
        terms=self.terms or [({j:(Q(1),Q(0),Q(0)) for j in p},{})]
        for n,(v,u) in enumerate(terms):
            fs.append(tuple(tuple(sum(inv(b,x)*v[j][b] for b in range(3)) for x in range(3)) for j in p))
            for s in range(3*r+1):
                blocks[n,s]={x:sum(u.get((s,tuple(e[a.index(j)] for j in self.active)),Q(0))*prod(inv(b,c) for b,c in zip(e,x)) for e in sites(k)) for x in sites(k)}
        return fs,blocks,k,r,order


def export_value(inputs,x):
    fs,blocks,k,r,order=inputs
    a=tuple(c for c,(tag,_) in zip(x,order) if tag=='a')
    p=tuple(c for c,(tag,_) in zip(x,order) if tag=='p')
    return sum(blocks[n,shell(e)][a]*prod(inv(b,c)*sum(V[b][t]*v[t] for t in range(3)) for b,c,v in zip(e,p,f)) for n,f in enumerate(fs) for e in sites(r))

def dense_gate(x,js,G):
    def upd(p,y):
        q=list(p)
        for j,b in zip(js,y): q[j]=b
        return tuple(q)
    return {p:sum(G(tuple(p[j] for j in js),y)*x[upd(p,y)] for y in sites(len(js))) for p in x}

def main():
    rng=Random(77); checks=0; exports=0; close_counts=[0,0]
    # Poison unsupported shells: they are invisible to the actual term,
    # but can create spurious ratio-cycle obstructions to closing.
    D=Dynamic([[(1,0,0),(1,1,1),(1,1,1)]])
    D.open(1);D.open(2)
    p,u=D.terms[0]
    for (s,x) in u:
        if s!=0:u[s,x]=Q(1+x[0]+2*x[1]+s*x[0]*x[1])
    X={x:D.value(x) for x in sites(3)}
    D.close(2);assert len(D.terms)==1
    D.close(1);assert len(D.terms)==1
    assert all(D.value(x)==v for x,v in X.items())
    D.open(2);assert all(D.value(x)==v for x,v in X.items())
    print('support-aware close/reopen: poisoned invisible shells PASS',flush=True)

    # Generate rank-one partial matrices, including zero rows/columns.
    for _ in range(500):
        v=[Q(rng.randrange(-2,3)) for j in range(3)]; u=[Q(rng.randrange(-2,3)) for j in range(5)]
        rows={i:{j:u[i]*v[j] for j in range(3) if rng.randrange(2)} for i in range(5)}
        z,w=rank_one(rows); assert all(z[i]*w[j]==x for i,row in rows.items() for j,x in row.items()); checks+=1
    assert rank_one({0:{0:Q(1),1:Q(0)},1:{0:Q(1),1:Q(1)}}) is None
    assert rank_one({0:{0:Q(1),1:Q(1)},1:{1:Q(1),2:Q(1)},2:{0:Q(1),2:Q(2)}}) is None
    for d in range(1,5):
        for trial in range(4):
            fs=[[tuple(Q(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(3)) for _ in range(d)] for _ in range(2)]
            D=Dynamic(fs); X={p:sum(prod_term(f,p) for f in fs) for p in sites(d)}
            def check():
                nonlocal checks
                assert all(D.value(p)==v for p,v in X.items()); checks+=len(X)
            check()
            for j in range(d):
                D.open(j); check()
                h=lambda s:Q((-1)**s,s+1)
                D.multiplier(h); X={p:v*h(shell(p)) for p,v in X.items()}; check()
                M=[[Q(rng.randrange(-2,3)) for _ in range(3)] for _ in range(3)]
                G=lambda a,b:M[a[0]][b[0]]
                D.gate([j],G); X=dense_gate(X,[j],G); check()
                D.close(j); check()
            assert D.peak_active==1
            # Reopen in reversed original order and test full physical export.
            for j in reversed(range(min(d,2))): D.open(j)
            check()
            inputs=D.observer_inputs()
            for p in sites(d):
                want=sum(v*prod(inv(b,c) for b,c in zip(e,p)) for e,v in X.items())
                assert export_value(inputs,p)==want; exports+=1
            close_counts=[a+b for a,b in zip(close_counts,D.closes)]
    # Disjoint pair gates: bounded simultaneous opening is NOT a bound
    # on retained factors. Each gate maps |00> to |01>+|10> on its pair.
    growth=[]
    for m in range(1,5):
        D=Dynamic([[(1,0,0)]*(2*m)])
        G=lambda a,b: Q(a in ((0,1),(1,0)) and b==(0,0))
        for j in range(m):
            D.open(j); D.open(j+m); D.gate([j,j+m],G); D.close(j+m); D.close(j)
        assert D.peak_active==2
        assert all(D.value(p)==int(all((p[j],p[j+m]) in ((0,1),(1,0)) for j in range(m))) for p in sites(2*m))
        checks+=3**(2*m); growth.append(len(D.terms))
    print("disjoint-pair retained factors:",growth,flush=True)
    # 63 coordinates, each opened and closed once; independent local gates
    # preserve one product term. Only sampled amplitudes, no dense grid.
    d=63; f=[(Q(1),Q(2),Q(3))]*d; D=Dynamic([f]); expected=list(f)
    G=lambda a,b: Q(a[0]==(b[0]+1)%3)
    for j in range(d):
        D.open(j); D.gate([j],G); D.close(j)
        expected[j]=tuple(f[j][(a-1)%3] for a in range(3))
        assert len(D.terms)==1
    for _ in range(20):
        x=tuple(rng.randrange(3) for _ in range(d)); assert D.value(x)==prod_term(expected,x); checks+=1
    assert D.peak_active==1 and D.peak_terms==1
    print(f'PASS {checks} exact controls; {exports} physical exports; small-run rank-one/split closes {close_counts}; disjoint-pair factor growth={growth}; depth63 peak active={D.peak_active}, peak terms={D.peak_terms}',flush=True)

def prod_term(f,p):
    z=Q(1)
    for v,a in zip(f,p): z*=v[a]
    return z

if __name__=='__main__': main()
