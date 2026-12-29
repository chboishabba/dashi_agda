#!/usr/bin/env python3
"""Paper9-inspired component shell tree; original path basis and integer observer."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, prod
from collections import defaultdict
from random import Random
from check_cut68_shared_cylinder import Meter, extend
from check_cut73_root_ticket import walk

E=(0,1,3); V=((1,1,1),(1,0,-1),(1,-2,1)); W=(2,3,1)
def sites(k): return product(range(3),repeat=k)
def shell(p): return sum(E[j] for j in p)
def weight(e,x): return prod(W[j]*V[j][a] for j,a in zip(e,x))
def join(a,b,m): return extend(a,[(s,t,w) for (s,t),w in b.items()],m)

class ComponentTree:
    def __init__(self,groups,terms,hs,primitive=True):
        self.groups=tuple(tuple(g) for g in groups); self.d=sum(map(len,groups))
        assert groups and terms and len(hs)==len(terms)
        assert sorted(j for g in groups for j in g)==list(range(self.d)) and all(groups)
        self.owner={j:(i,b) for i,g in enumerate(groups) for b,j in enumerate(g)}
        self.primitive=primitive; self.max_raw_bits=0; self.max_stored_bits=0; self.max_scale_bits=0; self.m=Meter(); self.reads=0; self.joins=0; self.leaves=0; self.p=(); self.candidates={}
        ds=[lcm(*(Q(v).denominator for f in terms for v in f[i].values())) for i in range(len(groups))]
        H=lcm(*(Q(h(s)).denominator for h in hs for s in range(3*self.d+1)))
        self.scale=(prod(ds)*H*6**self.d)**2
        self.h=[[int(Q(h(s))*H) for s in range(3*self.d+1)] for h in hs]
        self.terms=[[{e:int(Q(v)*ds[i]) for e,v in f[i].items() if v} for i in range(len(groups))] for f in terms]
        self.pairs=[(a,b) for a in range(len(terms)) for b in range(a,len(terms))]
        self.masks=[(None,)*len(g) for g in groups]
        self.trees=[self.build(a,b,0,len(groups)) for a,b in self.pairs]
    def leaf(self,a,b,i,mask):
        self.leaves+=1; z=defaultdict(int)
        u,v=self.terms[a][i],self.terms[b][i]; k=len(mask)
        # Acquire local fixed/free Gram directly. No global fine states.
        for e,x in u.items():
            for f,y in v.items():
                g=1
                for j,h,c in zip(e,f,mask):
                    if c is None: g*=6*W[j] if j==h else 0
                    else: g*=W[j]*V[j][c]*W[h]*V[h][c]
                    if not g: break
                if g: z[shell(e),shell(f)]+=x*y*g
        return {key:v for key,v in z.items() if v}
    def pack(self,z,scale):
        # Paper9 positive content witness: never discard its signed reconstruction.
        self.max_raw_bits=max(self.max_raw_bits,max((abs(x).bit_length() for x in z.values()),default=0))
        if not z: return {},1
        g=gcd(*z.values()) if self.primitive else 1
        assert g>0 and all(v%g==0 for v in z.values())
        out={k:v//g for k,v in z.items()}
        assert all(g*out[k]==v for k,v in z.items())
        scale*=g
        self.max_stored_bits=max(self.max_stored_bits,max(abs(x).bit_length() for x in out.values()))
        self.max_scale_bits=max(self.max_scale_bits,scale.bit_length())
        return out,scale
    def leaf_node(self,a,b,i,mask):
        z,g=self.pack(self.leaf(a,b,i,mask),1)
        return (i,i+1,z,None,None,g)
    def node(self,l,r):
        self.joins+=1
        z,g=self.pack(join(l[2],r[2],self.m),l[5]*r[5])
        return (l[0],r[1],z,l,r,g)
    def build(self,a,b,l,r):
        if r-l==1: return self.leaf_node(a,b,l,self.masks[l])
        c=(l+r)//2; return self.node(self.build(a,b,l,c),self.build(a,b,c,r))
    def update(self,a,b,t,i,mask):
        l,r,_,left,right,_=t
        if r-l==1: return self.leaf_node(a,b,i,mask)
        return self.node(self.update(a,b,left,i,mask),right) if i<left[1] else self.node(left,self.update(a,b,right,i,mask))
    def child(self,x):
        if x not in self.candidates:
            i,j=self.owner[len(self.p)]; mask=list(self.masks[i]); mask[j]=x; mask=tuple(mask)
            self.candidates[x]=(i,mask,[self.update(a,b,t,i,mask) for (a,b),t in zip(self.pairs,self.trees)])
        return self.candidates[x]
    def mass(self,trees):
        z=sum((1 if a==b else 2)*t[5]*sum(w*self.h[a][s]*self.h[b][q] for (s,q),w in t[2].items()) for (a,b),t in zip(self.pairs,trees))
        assert z>=0
        return z
    def read(self,p):
        self.reads+=1
        if p==self.p: return self.mass(self.trees)
        assert p[:-1]==self.p and len(p)==len(self.p)+1
        return self.mass(self.child(p[-1])[2])
    def advance(self,x):
        i,mask,ts=self.child(x); self.masks[i]=mask; self.trees=ts; self.p+=(x,); self.candidates.clear()


def dense(groups,terms,hs):
    d=sum(map(len,groups)); modes=list(sites(d)); vals={}
    for e in modes:
        vals[e]=sum(h(shell(e))*prod(f[i].get(tuple(e[j] for j in g),0) for i,g in enumerate(groups)) for f,h in zip(terms,hs))
    return {p:sum(v*Q(weight(e,p),6**d) for e,v in vals.items())**2 for p in modes}

def main():
    rng=Random(78); checks=routes=0
    for groups in [((0,),),((1,0),),((0,2),(1,)),((0,2),(3,1)),((1,),(0,2),(3,))]:
        d=sum(map(len,groups)); terms=[[{e:Q(rng.randrange(-2,3),rng.randrange(1,4)) for e in sites(len(g))} for g in groups] for _ in range(2)]
        hs=[lambda s:Q((-1)**s,s+1),lambda s:3-s]; fine=dense(groups,terms,hs)
        for n in range(d+1):
            for p in sites(n):
                for primitive in (False,True):
                    T=ComponentTree(groups,terms,hs,primitive)
                    for x in p: T.advance(x)
                    assert T.read(p)==T.scale*sum(w for q,w in fine.items() if q[:n]==p); checks+=1
        for ticket in (0,1,2):
            T=ComponentTree(groups,terms,hs); N=T.read(()); u=(0,N//2,N-1)[ticket]
            p,lo,w,q=walk(d,N,u,T.read,T.advance)
            assert T.reads==1+2*d and lo==T.scale*sum(v for x,v in fine.items() if x<p) and w==T.scale*fine[p] and lo<=u<lo+w
            routes+=1
        print('d',d,'groups',groups,'PASS',flush=True)
    # Fixed-shell correlated pairs across the spatial cut: retain components,
    # not 2^31 expanded factors. Last singleton is the constant mode.
    m=31; groups=tuple((j,j+m) for j in range(m))+((62,),)
    pair={(0,1):Q(1),(1,0):Q(1)}; terms=[[pair]*m+[{(0,):Q(1)}]]; hs=[lambda s:Q((-1)**s,s+1)]
    def analytic(T,p):
        val=hs[0](m)**2
        for g,f in zip(groups,terms[0]):
            val*=sum(sum(w*Q(weight(e,x),6**len(g)) for e,w in f.items())**2 for x in sites(len(g)) if all(j>=len(p) or p[j]==a for j,a in zip(g,x)))
        return T.scale*val
    receipts=[]
    for primitive in (False,True):
        T=ComponentTree(groups,terms,hs,primitive); N=T.read(())
        assert N==analytic(T,())
        def read(p):
            got=T.read(p); assert got==analytic(T,p); return got
        p,lo,w,q=walk(63,N,N//2,read,T.advance)
        assert w==analytic(T,p) and T.reads==127
        receipts.append((N,p,lo,w))
        print('depth63: primitive',primitive,'components',len(groups),'spectral entries',2*m+1,'mass reads',T.reads,'tree joins',T.joins,'leaf acquisitions',T.leaves,'join multiply',T.m.mul,'join add',T.m.add,'peak raw operand bits',T.max_raw_bits,'peak stored coefficient bits',T.max_stored_bits,'peak scale bits',T.max_scale_bits,flush=True)
    assert receipts[0]==receipts[1]
    print('PASS',checks,'exact small prefix masses,',routes,'ticket routes, 254 analytic depth63 mass reads',flush=True)

if __name__=='__main__': main()
