#!/usr/bin/env python3
"""Interleaved active/passive observation on the existing Cut68/76 tables."""
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from random import Random
from check_cut68_shared_cylinder import OnlineShell
from check_cut76_active_block import sites, run, block
from check_cut73_root_ticket import walk, walk_bits


class ActiveOnline(OnlineShell):
    """Readout channels are active physical sites, not new passive tables.

    `order` lists the original axes as ('a' or 'p', local index), retaining
    the local order in each block. All input factors and active block
    coefficients are acquired before observation. Integer scaling is common
    to EVERY cylinder, including zero and cancelling masses.
    """
    def __init__(self, fs, blocks, k, r, order):
        assert fs and all(len(f)==r for f in fs)
        assert [i for tag,i in order if tag=='a']==list(range(k))
        assert [i for tag,i in order if tag=='p']==list(range(r))
        assert len(order)==k+r
        self.k=k;self.r=r;self.order=tuple(order);self.active=tuple(sites(k))
        self.ap=();self.full=();self.mass_reads=0
        # Per-axis common denominator, paid only on the supplied factors.
        ds=[lcm(*(Q(x).denominator for f in fs for x in f[i])) for i in range(r)]
        D=prod(ds)
        E=lcm(*(Q(blocks[a,s][i]).denominator for a in range(len(fs))
                for s in range(3*r+1) for i in self.active))
        def integer(x):
            x=Q(x);assert x.denominator==1;return x.numerator
        factors=[tuple(tuple(integer(Q(x)*d) for x in u) for u,d in zip(f,ds)) for f in fs]
        self.blocks={(a,s):{i:integer(Q(blocks[a,s][i])*E) for i in self.active}
                     for a in range(len(fs)) for s in range(3*r+1)}
        self.scale=(D*E*6**r)**2
        self.indices=list((a,b) for a in range(len(fs)) for b in range(a,len(fs)))
        super().__init__(factors,0)
        self.channel_memo={}
    @classmethod
    def from_dynamic(cls, state):
        """Use the actual dynamic state export, then the SAME observer."""
        return cls(*state.observer_inputs())
    def channel_response(self,pair,level,s,q,site):
        key=(pair,level,s,q,site)
        if key in self.channel_memo:return self.channel_memo[key]
        if level==self.r:
            a,b=self.indices[pair]
            z=self.m.times(self.blocks[a,s][site],self.blocks[b,q][site])
        else:
            z=0
            for j,h,w in self.pairs[pair][1][level]:
                if w:z=self.m.plus(z,self.m.times(w,self.channel_response(pair,level+1,s+j,q+h,site)))
        self.channel_memo[key]=z
        return z
    def read(self,p):
        assert p==self.full or (len(p)==len(self.full)+1 and p[:-1]==self.full)
        ap=self.ap;tabs=self.acc;level=len(self.p)
        if p!=self.full:
            x=p[-1];assert x in (0,1,2)
            if self.order[len(self.full)][0]=='a':ap+=(x,)
            else:tabs=self.child(x);level+=1
        self.mass_reads+=1
        z=0
        for h,tab in enumerate(tabs):
            for (s,q),w in tab.items():
                for i in self.active:
                    if i[:len(ap)]==ap:
                        v=self.channel_response(h,level,s,q,i)
                        z=self.m.plus(z,self.m.times(self.pairs[h][0],self.m.times(w,v)))
        assert isinstance(z,int) and z>=0
        return z
    def advance(self,x):
        assert x in (0,1,2)
        if self.order[len(self.full)][0]=='a':self.ap+=(x,)
        else:super().advance(x)
        self.full+=(x,)


def main():
    rng=Random(77);checks=routes=tickets=0
    for k,r in [(0,2),(1,0),(1,2),(2,2)]:
        fs=[tuple(tuple(Q(rng.randrange(-2,3),rng.randrange(1,4)) for _ in range(3)) for _ in range(r)) for _ in range(2)]
        us=[{p:Q(rng.randrange(-2,3),rng.randrange(1,4)) for p in sites(k)} for _ in fs]
        rot=lambda p:((p[0]+1)%3,)+p[1:] if p else p
        ops=[('h',lambda s:Q((-1)**s,s+1)),('g',rot),('h',lambda s:3-s)]
        dense={p:sum(u[p[:k]]*prod(f[i][a] for i,a in enumerate(p[k:])) for u,f in zip(us,fs)) for p in sites(k+r)}
        expected=run(dense,k,r,ops)
        blocks={(a,s):block(u,k,s,ops) for a,u in enumerate(us) for s in range(3*r+1)}
        # Every order-preserving interleaving of the two original blocks.
        from itertools import combinations
        for active_positions in combinations(range(k+r),k):
            ap=set(active_positions);a=b=0;order=[]
            for i in range(k+r):
                if i in ap:order.append(('a',a));a+=1
                else:order.append(('p',b));b+=1
            def reorder(p):return tuple(p[i if tag=='a' else k+i] for tag,i in order)
            fine={reorder(p):x*x for p,x in expected.items()}
            for trial in range(5):
                online=ActiveOnline(fs,blocks,k,r,order);scale=online.scale
                def read(p):
                    nonlocal checks
                    got=online.read(p)
                    assert got==scale*sum(w for q,w in fine.items() if q[:len(p)]==p)
                    checks+=1;return got
                N=read(())
                if N==0:continue
                tape=tuple(rng.randrange(2) for _ in range(48))
                p,bits,q=walk_bits(k+r,N,tape,read,online.advance)
                assert p is not None and q+1==online.mass_reads==1+2*(k+r)
                z=0
                for bit in tape[:bits]:z=2*z+bit
                lo=sum(w for q,w in fine.items() if q<p)*scale
                w=fine[p]*scale
                assert lo*(1<<bits)<=N*z and N*(z+1)<=(lo+w)*(1<<bits)
                routes+=1
            # Same scaled table and original integer root ticket, no new RNG.
            for which in (0,1,2):
                online=ActiveOnline(fs,blocks,k,r,order);N=online.read(())
                if not N:continue
                u=(0,N//2,N-1)[which]
                p,lo,w,q=walk(k+r,N,u,online.read,online.advance)
                assert lo==online.scale*sum(v for x,v in fine.items() if x<p)
                assert w==online.scale*fine[p] and lo<=u<lo+w
                assert q+1==online.mass_reads==1+2*(k+r)
                tickets+=1
        print(f'k={k} r={r}: all interleavings PASS',flush=True)
    # Depth 63, active axis in the middle of the original spatial order.
    k,r=1,62;fs=[((1,0,-1),)*r];u={(0,):Q(2),(1,):Q(-1),(2,):Q(3)}
    ops=[('h',lambda s:Q((-1)**s,s+1)),('g',lambda p:((p[0]+1)%3,)),('h',lambda s:3-s)]
    blocks={(0,s):block(u,k,s,ops) for s in range(3*r+1)}
    order=[('p',i) for i in range(31)]+[('a',0)]+[('p',i) for i in range(31,r)]
    online=ActiveOnline(fs,blocks,k,r,order)
    exact=block(u,k,r,ops)
    def read(p):
        pa=tuple(x for x,(tag,i) in zip(p,order) if tag=='a')
        pb=tuple(x for x,(tag,i) in zip(p,order) if tag=='p')
        want=sum(v*v for i,v in exact.items() if i[:len(pa)]==pa)*(0 if 1 in pb else 2**(r-len(pb)))
        got=online.read(p);assert got==online.scale*want;return got
    N=read(());p,bits,q=walk_bits(63,N,(0,)*256,read,online.advance)
    assert p is not None and online.mass_reads==127
    print('depth63:',online.mass_reads,'mass reads;',len(online.channel_memo),'channel memo states;',online.peak_prefix,'prefix keys;',bits,'bits',flush=True)
    print('PASS',checks,'exact interleaved masses,',routes,'dyadic routes,',tickets,'integer tickets',flush=True)

if __name__=='__main__':main()
