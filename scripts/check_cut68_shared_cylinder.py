#!/usr/bin/env python3
"""Public path-product cylinder control: shared prefix/suffix contractions.
Exact integers, supplied product terms, fixed terminal horizon; no dense input.
"""
from collections import defaultdict
from itertools import product
from math import prod
from random import Random
from time import perf_counter
import check_hyperfabric_27_729_19683_refinement as G

V = ((1,1,1),(1,0,-1),(1,-2,1))
W = (2,3,1)
LAM = (0,1,3)

class Meter:
    def __init__(self): self.mul = self.add = 0
    def times(self,a,b): self.mul += 1; return a*b
    def plus(self,a,b): self.add += 1; return a+b


def power(x,n,m):
    a=1
    while n:
        if n&1: a=m.times(a,x)
        n//=2
        if n: x=m.times(x,x)
    return a


def kernels(terms,t,m):
    d=len(terms[0]); assert all(len(f)==d for f in terms)
    assert t>=0
    h=[]
    for f in terms:
        hf=[]
        for a,b,c in f:
            q=m.plus(a,c)
            hf.append((m.plus(q,b),m.plus(a,-c),m.plus(q,-m.times(2,b))))
        h.append(hf)
    powers=[power(3-s,t,m) for s in range(3*d+1)]
    pairs=[]
    for a in range(len(h)):
        for b in range(a,len(h)):
            free=[]; fixed=[]
            for u,v in zip(h[a],h[b]):
                free.append([(LAM[j],LAM[j],m.times(6*W[j],m.times(u[j],v[j]))) for j in range(3)])
                fixed.append([[(LAM[j],LAM[k],m.times(m.times(W[j]*V[j][x],u[j]),m.times(W[k]*V[k][x],v[k]))) for j in range(3) for k in range(3)] for x in range(3)])
            pairs.append((1 if a==b else 2,free,fixed))
    return powers,pairs


def extend(acc,local,m):
    out=defaultdict(int)
    for (s,q),z in acc.items():
        for j,k,w in local:
            if w: out[s+j,q+k]=m.plus(out[s+j,q+k],m.times(z,w))
    return {key:v for key,v in out.items() if v}


def read(acc,powers,m):
    out=0
    for (s,q),z in acc.items(): out=m.plus(out,m.times(m.times(z,powers[s]),powers[q]))
    return out


def stateless(terms,t,queries,rebuild=False):
    m=Meter(); results=[]
    if not rebuild: powers,pairs=kernels(terms,t,m)
    for p in queries:
        if rebuild: powers,pairs=kernels(terms,t,m)
        total=0
        for scale,free,fixed in pairs:
            acc={(0,0):1}
            for i,local in enumerate(free):
                acc=extend(acc,fixed[i][p[i]] if i<len(p) else local,m)
            total=m.plus(total,m.times(scale,read(acc,powers,m)))
        results.append(total)
    return results,m


def shared(terms,t,queries):
    """Process pairs sequentially; cache only the explicitly demanded trie.
    The suffix is a diagonal shell polynomial, not a full fine field.
    No sampling or inference of product terms is attempted.
    """
    m=Meter(); powers,pairs=kernels(terms,t,m); d=len(terms[0])
    children=defaultdict(set); demanded=set(queries)
    for p in demanded:
        assert len(p)<=d and all(x in (0,1,2) for x in p)
        for i,x in enumerate(p): children[p[:i]].add(x)
    totals={p:0 for p in demanded}; peak=0; maxbits=0
    for scale,free,fixed in pairs:
        suffix=[None]*(d+1); suffix[d]={(0,0):1}
        for i in range(d-1,-1,-1): suffix[i]=extend(suffix[i+1],free[i],m)
        suffixkeys=sum(map(len,suffix))
        def visit(p,acc,ancestor_keys):
            nonlocal peak,maxbits
            peak=max(peak,suffixkeys+ancestor_keys+len(acc))
            maxbits=max(maxbits,max((abs(v).bit_length() for v in acc.values()),default=0))
            if p in demanded:
                mass=0
                for (s,q),z in acc.items():
                    response=0
                    for (j,k),v in suffix[len(p)].items():
                        response=m.plus(response,m.times(m.times(v,powers[s+j]),powers[q+k]))
                    mass=m.plus(mass,m.times(z,response))
                totals[p]=m.plus(totals[p],m.times(scale,mass))
            for x in sorted(children[p]):
                visit(p+(x,),extend(acc,fixed[len(p)][x],m),ancestor_keys+len(acc))
        visit((),{(0,0):1},0)
    return [totals[p] for p in queries],m,peak,maxbits


class OnlineShell:
    """Adaptive prefix walk using Cut68 kernels; memoize free suffix readout.
    One live selected prefix, at most two speculative child tables, no fine grid.
    Explicitly count arithmetic, memo states and live prefix-table keys.
    """
    def __init__(self,terms,t,multiplier=None):
        self.d=len(terms[0]) if terms else 0
        self.m=Meter();self.p=();self.queries=0;self.peak_prefix=0
        self.powers,self.pairs=kernels(terms,t,self.m) if terms else ([],[])
        if multiplier is not None:self.powers=[multiplier(s) for s in range(3*self.d+1)]
        self.acc=[{(0,0):1} for _ in self.pairs];self.pending={};self.memo={}
        self._peak()
    def _peak(self):
        self.peak_prefix=max(self.peak_prefix,sum(map(len,self.acc))+sum(len(a) for tabs in self.pending.values() for a in tabs))
    def response(self,k,i,s,q):
        key=(k,i,s,q)
        if key in self.memo:return self.memo[key]
        if i==self.d:v=self.m.times(self.powers[s],self.powers[q])
        else:
            v=0
            for a,b,w in self.pairs[k][1][i]:
                if w:v=self.m.plus(v,self.m.times(w,self.response(k,i+1,s+a,q+b)))
        self.memo[key]=v
        return v
    def child(self,x):
        if x not in self.pending:
            i=len(self.p)
            self.pending[x]=[extend(a,p[2][i][x],self.m) for a,p in zip(self.acc,self.pairs)]
            self._peak()
        return self.pending[x]
    def read(self,p):
        assert p==self.p or (p[:-1]==self.p and len(p)==len(self.p)+1)
        tabs=self.acc if p==self.p else self.child(p[-1]);self.queries+=1
        v=0
        for k,a in enumerate(tabs):
            z=0
            for (s,q),w in a.items():z=self.m.plus(z,self.m.times(w,self.response(k,len(p),s,q)))
            v=self.m.plus(v,self.m.times(self.pairs[k][0],z))
        return v
    def advance(self,x):
        # Discard rejected alternatives before computing an unqueried third table.
        if x not in self.pending:self.pending.clear()
        self.acc=self.child(x);self.pending.clear();self.p+=(x,);self._peak()


def original_terms(d):
    out=[]
    def term(*axes):
        f=[(1,1,1)]*d
        for i,v in axes: f[i]=v
        out.append(f)
    term((0,(-2,0,2))); term((1,(3,0,-3))); term((2,(1,0,1)))
    term((d-1,(-4,0,4))); term((0,(-1,0,1)),(d-1,(-1,0,1)))
    term((d//2,(-1,0,-1))); term()
    return out


def dense(terms,d,t):
    a={p:sum(prod(v[x] for v,x in zip(f,p)) for f in terms) for p in product(range(3),repeat=d)}
    for _ in range(t):
        a={p:3*x-G.laplace(lambda y:a[tuple(z+1 for z in y)],tuple(z-1 for z in p)) for p,x in a.items()}
    return a


def main():
    rng=Random(68); checks=splits=0
    for d in (2,3,4,6,9):
        terms=original_terms(d) if d>=3 else [[tuple(rng.randrange(-2,3) for _ in range(3)) for _ in range(d)] for _ in range(3)]
        for t in (0,1,3):
            if d<=4: queries=[p for k in range(d+1) for p in product(range(3),repeat=k)]
            else:
                paths=[tuple(rng.randrange(3) for _ in range(d)) for _ in range(4)]
                queries=sorted({()}|{p[:k]+(x,) for p in paths for k in range(d) for x in range(3)})
            start=perf_counter(); got,m,peak,bits=shared(terms,t,queries); elapsed=perf_counter()-start
            ref,n=stateless(terms,t,queries)
            cold,c=stateless(terms,t,queries,rebuild=True)
            assert got==ref==cold
            a=dense(terms,d,t); masses=defaultdict(int)
            for p,x in a.items():
                for k in range(d+1): masses[p[:k]]+=x*x
            assert all(v==6**(2*d)*masses[p] for p,v in zip(queries,got))
            checks+=3*len(queries); table=dict(zip(queries,got))
            for p,v in table.items():
                if all(p+(x,) in table for x in range(3)):
                    assert v==sum(table[p+(x,)] for x in range(3)); splits+=1
            print(f'd={d} t={t} queries={len(queries)} shared mul/add={m.mul}/{m.add} once-acquired={n.mul}/{n.add} rebuilt={c.mul}/{c.add} peak retained keys={peak} prefix bits={bits} shared seconds={elapsed:.4f}')
    d=60; t=32; terms=[[(1,0,-1)]*d]
    queries=[(0,)*k for k in range(d+1)]
    got,m,peak,bits=shared(terms,t,queries)
    assert all(v==6**(2*d)*2**(d-k)*(3-d)**(2*t) for k,v in enumerate(got))
    # No dense comparator for large depth. Independent analytic eigenmode.
    print(f'd=60 analytic {len(queries)} prefixes; shared mul/add={m.mul}/{m.add}; retained keys={peak}; no fine allocation')
    assert shared([[(1,1,1)],[(-1,-1,-1)]],2,[(),(0,),(1,),(2,)])[0]==[0]*4
    print(f'PASS {checks} exact comparisons, {splits} parent-child sums; 61 large-depth analytic values and cancellation')

if __name__=='__main__':
    main()
