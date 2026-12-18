#!/usr/bin/env python3
"""Fixed-shell binary fibres: exact physical mass, not binary-label sampling."""
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from random import Random
from check_cut73_root_ticket import walk

SIGN=(1,0,-1)

def gram(a,b,mask):
    return sum((a[0]*SIGN[y]+a[1]*SIGN[x])*(b[0]*SIGN[y]+b[1]*SIGN[x])
               for x,y in product(range(3),repeat=2)
               if all(c is None or c==v for c,v in zip(mask,(x,y))))

class BinaryFibre:
    def __init__(self,groups,terms,h):
        self.groups=tuple(groups); self.d=2*len(groups)
        assert sorted(j for g in groups for j in g)==list(range(self.d))
        assert terms and len(h)==len(terms) and all(len(t)==len(groups) for t in terms)
        self.owner={j:(i,k) for i,g in enumerate(groups) for k,j in enumerate(g)}
        ds=[lcm(*(Q(v).denominator for t in terms for v in t[i])) for i in range(len(groups))]
        H=lcm(*(Q(v).denominator for v in h))
        self.scale=(H*prod(ds)*6**len(groups))**2
        f=[[tuple(int(Q(v)*di) for v in a) for a,di in zip(t,ds)] for t in terms]
        self.h=[int(Q(v)*H) for v in h]
        self.pairs=[(a,b) for a in range(len(f)) for b in range(a,len(f))]
        masks=list(product((None,0,1,2),repeat=2))
        self.tables=[[{p:gram(f[a][i],f[b][i],p) for p in masks} for i in range(len(groups))] for a,b in self.pairs]
        self.masks=[(None,None)]*len(groups); self.p=(); self.reads=0; self.divisions=0; self.updates=0
        self.state=[]
        for tab in self.tables:
            vals=[t[(None,None)] for t in tab]
            self.state.append((sum(v==0 for v in vals),prod(v for v in vals if v)))
    def candidate(self,x):
        i,j=self.owner[len(self.p)]; old=self.masks[i]; mask=list(old); mask[j]=x; mask=tuple(mask)
        out=[]
        for (zeros,z),tab in zip(self.state,self.tables):
            a,b=tab[i][old],tab[i][mask]
            if a:
                q,r=divmod(z,a); assert r==0 and q*a==z; z=q; self.divisions+=1
            else: zeros-=1
            if b: z*=b
            else: zeros+=1
            assert zeros>=0
            out.append((zeros,z)); self.updates+=1
        return i,mask,out
    def mass(self,state):
        z=sum((1 if a==b else 2)*self.h[a]*self.h[b]*p for (a,b),(zeros,p) in zip(self.pairs,state) if zeros==0)
        assert z>=0
        return z
    def read(self,p):
        self.reads+=1
        if p==self.p:return self.mass(self.state)
        assert len(p)==len(self.p)+1 and p[:-1]==self.p
        return self.mass(self.candidate(p[-1])[2])
    def advance(self,x):
        i,mask,self.state=self.candidate(x); self.masks[i]=mask; self.p+=(x,)

def dense(groups,terms,h):
    # Independent literal inverse rows for the actual path basis.
    V=((1,1,1),(1,0,-1),(1,-2,1)); N=(3,2,6)
    d=2*len(groups); out={}
    for p in product(range(3),repeat=d):
        z=Q(0)
        for t,w in zip(terms,h):
            for bits in product(range(2),repeat=len(groups)):
                e=[0]*d
                for (i,j),b in zip(groups,bits):e[i]=b;e[j]=1-b
                z+=w*prod(a[b] for a,b in zip(t,bits))*prod(Q(V[b][x],N[b]) for b,x in zip(e,p))
        out[p]=z*z
    return out

def main():
    rng=Random(79); masses=routes=zero=0
    for m in (1,2,3):
        groups=tuple((i,i+m) for i in range(m))
        for trial in range(4):
            terms=[[tuple(Q(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(2)) for _ in groups] for _ in range(2)]
            h=[Q(1,3),Q(-2,5)]; fine=dense(groups,terms,h)
            for n in range(2*m+1):
                for p in product(range(3),repeat=n):
                    T=BinaryFibre(groups,terms,h)
                    for x in p:T.advance(x)
                    z=T.read(p);assert z==T.scale*sum(v for q,v in fine.items() if q[:n]==p)
                    masses+=1;zero+=int(z==0)
            T=BinaryFibre(groups,terms,h);N=T.read(())
            if N:
                for u in (0,N//2,N-1):
                    T=BinaryFibre(groups,terms,h);assert T.read(())==N
                    p,lo,w,q=walk(2*m,N,u,T.read,T.advance)
                    assert T.reads==1+4*m and w==T.scale*fine[p] and lo==T.scale*sum(v for x,v in fine.items() if x<p)
                    routes+=1
        print('m',m,'PASS',flush=True)
    # Signed cross pair vanishes at the root but becomes nonzero after a pin.
    T=BinaryFibre(((0,1),),[[(1,0)],[(0,1)]],[1,1]);assert T.state[1][0]==1
    T.advance(0);T.advance(0);assert T.state[1][0]==0 and T.state[1][1]==1
    # Original Cut77 obstruction at 31 pairs, no expanded factors.
    m=31; groups=tuple((i,i+m) for i in range(m)); terms=[[(1,1)]*m]; h=[Q(-1,32)]
    T=BinaryFibre(groups,terms,h);N=T.read(())
    def exact(p):
        return T.scale*h[0]**2*prod(Q(gram((1,1),(1,1),tuple(p[j] if j<len(p) else None for j in g)),36) for g in groups)
    def read(p):
        z=T.read(p);assert z==exact(p);return z
    assert N==exact(())
    p,lo,w,q=walk(2*m,N,N//2,read,T.advance);assert w==exact(p) and T.reads==125
    print('depth62:',T.reads,'mass reads;',T.updates,'pair-product updates;',T.divisions,'exact divisions;',len(T.tables[0])*16,'cached mask entries;',N.bit_length(),'root bits',flush=True)
    # Same source, same physical route as the existing generic component tree.
    from check_cut78_component_tree import ComponentTree
    U=BinaryFibre(groups,terms,h)
    C=ComponentTree(groups,[[{(0,1):Q(1),(1,0):Q(1)} for _ in groups]],[lambda s:h[0]])
    ratio=C.scale//U.scale; assert ratio==6**(2*m) and C.scale==ratio*U.scale
    root=U.read(());assert C.read(())==ratio*root
    def matched(p):
        z=U.read(p);assert C.read(p)==ratio*z;return z
    def advance(x):U.advance(x);C.advance(x)
    route=walk(2*m,root,root//2,matched,advance)
    assert route[:3]==(p,lo,w) and U.reads==C.reads==125
    print('matched component tree:',C.joins,'joins;',C.leaves,'leaf acquisitions;',C.m.mul,'join multiplications;',C.m.add,'join additions; scale ratio exact',flush=True)
    print('PASS',masses,'prefix masses,',zero,'zero masses,',routes,'ticket routes; zero recovery; 125 analytic depth62 reads',flush=True)
if __name__=='__main__':main()
