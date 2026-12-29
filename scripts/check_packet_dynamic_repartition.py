#!/usr/bin/env python3
"""TOE local residual updates and exact cached affine repartition.
Completed normalized affine packets only. Counters separate edge evaluation,
coefficient restrictions and affine intersection work; no runtime claim.
"""
from collections import OrderedDict
from itertools import product
import numpy as np
from check_affine_schreier_packet import (Packet, ResidualPacket, Basis,
    BudgetExceeded, explicit, inverse, undo, replay)
from check_hypervoxel_packet_prefix import (PersistentPrefixReceiver,
    PrefixReceiver, CosetPrefixCache, canonical_geometry, restrict_fibre)


def signature(pair):
    A,b = pair
    return A.tobytes(), b.tobytes()


class EdgeImages:
    """Bounded cache of pure affine edge evaluations, not reach witnesses."""
    def __init__(self, limit=10000):
        if limit < 0: raise ValueError('negative cache limit')
        self.limit = limit
        self.data = OrderedDict()

    def image(self, sig, A, b, x):
        k = (sig, tuple(x))
        if k in self.data:
            self.data.move_to_end(k)
            return self.data[k], True
        y = (A@x+b)%3
        if self.limit:
            self.data[k] = y
            if len(self.data)>self.limit: self.data.popitem(last=False)
        return y, False


class LocalPacket(Packet):
    """Retain witnessed translations; monotone addition extends old orbit.
    Deletion re-traverses current reachable classes using cached edge images.
    All words are indexed by the CURRENT exact generator inventory.
    """
    def __init__(self, n, inputs, cap=10000, previous=None, images=None):
        if cap < 1: raise BudgetExceeded('residual orbit budget exhausted')
        self.initialize(n, inputs)
        self.images = images if images is not None else EdgeImages()
        ids = tuple(range(1,len(inputs)+1))
        sig = {j:signature(self.generators[j]) for j in ids}
        bysig = {s:j for j,s in sig.items()}
        oldsig = {} if previous is None else {j:signature(pair) for j,pair in previous.generators.items() if j>0}
        remap = {j:bysig[s] for j,s in oldsig.items() if s in bysig}
        def translate(word):
            if any(abs(j) not in remap for j in word): return None
            return tuple(remap[abs(j)]*(1 if j>0 else -1) for j in word)
        self.retained_rank = 0
        if previous is not None:
            for v,w in zip(previous.basis.vectors,previous.basis.words):
                new = translate(w)
                if new is not None: self.basis.add(v,new)
            self.retained_rank = len(self.basis.rows)
        # Same-linear-part witnesses, including identity; close under conjugacy.
        I = np.eye(n,dtype=np.int64); reps = {I.tobytes():(self.zero,())}
        for j in ids:
            A,b = self.generators[j]
            e,u = reps.setdefault(A.tobytes(),(b,(j,)))
            self.basis.add((b-e)%3,undo(u)+(j,))
        self.close_translations(inputs)
        self.cosets = {}; queue = []
        self.evaluated = self.reused = self.seeded = self.skipped = 0
        def discover(x,w):
            z,_ = self.basis.reduce(x); k = tuple(z)
            if k in self.cosets: return
            if len(self.cosets)>=cap: raise BudgetExceeded('residual orbit budget exhausted')
            # Canonical point has an actual witness, corrected by a translation.
            word = w+self.basis.word((z-x)%3)
            self.cosets[k] = (z,word); queue.append((z,word))
        discover(self.zero,())
        monotone = previous is not None and len(remap)==len(oldsig)
        if monotone:
            assert all(not np.any(self.basis.reduce(v)[0]) for v in previous.basis.vectors)
            for x,w in previous.cosets.values():
                word = translate(w); assert word is not None
                discover(x,word)
            self.seeded = len(queue)
        new_ids = tuple(j for j in ids if sig[j] not in set(oldsig.values()))
        for i,(x,w) in enumerate(queue):
            active = new_ids if i<self.seeded else ids
            self.skipped += len(ids)-len(active)
            for j in active:
                A,b = self.generators[j]
                y,hit = self.images.image(sig[j],A,b,x)
                self.reused += hit; self.evaluated += not hit
                discover(y,w+(j,))
        self.size = len(self.cosets)*3**len(self.basis.rows)


def rows_of(vectors,n):
    B=Basis(n)
    for v in vectors: B.add(v,())
    R=np.array([r for _,r,_ in B.rows],dtype=np.int64).reshape(len(B.rows),n)
    piv=[p for p,_,_ in B.rows]
    for j in range(len(R)-1,-1,-1): R[:j]=(R[:j]-R[:j,piv[j],None]*R[j])%3
    return R,piv


def annihilator(B,n):
    R,piv=rows_of(B,n)
    F=np.zeros((n-len(piv),n),dtype=np.int64)
    for i,j in enumerate(k for k in range(n) if k not in piv):
        F[i,j]=1
        for k,p in enumerate(piv): F[i,p]=-R[k,j]%3
    return F


def intersection(base,B,other,otherB):
    """Coefficient fibre of (base+span B) intersect (other+span otherB)."""
    k=len(B); H=annihilator(otherB,len(base))
    a=np.zeros(k,dtype=np.int64); F=np.eye(k,dtype=np.int64)
    columns=B@H.T%3; offset=base@H.T%3; rhs=other@H.T%3
    checks=0
    for j,d in enumerate(rhs):
        checks+=1
        out=restrict_fibre(offset,columns,a,F,j,d)
        if out is None: return None,checks
        a,F=out
    return (a,F),checks


def cached(nodes,prefix):
    if prefix in nodes: return True,nodes[prefix]
    if any(p in nodes and nodes[p] is None for p in (prefix[:j] for j in range(len(prefix)))):
        return True,None
    return False,None


class CoveredCache(CosetPrefixCache):
    """Transfer only through an exact cover by disjoint OLD LIVE cosets."""
    def __init__(self, base,B,old):
        super().__init__(base,B)
        self.cover=[]; self.transfers=0; self.intersection_checks=0
        count=0
        for source in old:
            hit,k=intersection(base,B,source.base,source.B)
            self.intersection_checks+=k
            if hit is not None:
                count+=3**len(hit[1])
                # Snapshot cache, not the historical witness inventory.
                self.cover.append((source.base,source.B,dict(source.nodes)))
        if count != 3**len(B): self.cover=[]

    def slice(self,prefix):
        known,entry=cached(self.nodes,prefix)
        if known: return entry,0
        if self.cover:
            pieces=[]
            for b,B,nodes in self.cover:
                known,old=cached(nodes,prefix)
                if not known: break
                if old is None: continue
                a,F=old
                part,k=intersection(self.base,self.B,(b+a@B)%3,F@B%3)
                self.intersection_checks+=k
                if part is not None: pieces.append(part)
            else:
                # Complete disjoint cover -> union is exactly one affine slice.
                if pieces:
                    a=pieces[0][0]
                    vectors=[v for p,F in pieces for v in F]+[(p-a)%3 for p,F in pieces]
                    R,_=rows_of(vectors,len(self.B))
                    assert 3**len(R)==sum(3**len(F) for p,F in pieces)
                    entry=(a,R)
                else: entry=None
                self.nodes[prefix]=entry; self.transfers+=1
                return entry,0
        return super().slice(prefix)


class DynamicReceiver(PersistentPrefixReceiver):
    def __init__(self,packet,images=None):
        self.images=images if images is not None else EdgeImages()
        super().__init__(packet)

    def install(self,packet):
        old=list(self.live.values()); prior=set(self.pool)
        change=super().install(packet)
        for k in set(self.live)-prior:
            if old:
                c=self.live[k]; new=CoveredCache(c.base,c.B,old)
                self.live[k]=self.pool[k]=new
        return change

    def update(self,inputs,cap=10000):
        new=LocalPacket(self.packet.n,inputs,cap,self.packet,self.images)
        return self.install(new)


def main():
    rng=np.random.default_rng(369); n=2; I=np.eye(n,dtype=np.int64)
    cases=queries=positives=absent=evaluated=reused=skipped=transfers=0
    for _ in range(120):
        gs=[]
        for j in range(3):
            while True:
                A=rng.integers(0,3,(n,n))
                try: inverse(A); break
                except ValueError: pass
            gs.append((A,rng.integers(0,3,n)))
        d=DynamicReceiver(LocalPacket(n,gs[:2]))
        for inv in (gs[:2],gs,gs[::-1],gs[1:],[],gs[:2]):
            d.update(inv); cases+=1
            expected=explicit(n,inv); fresh=PrefixReceiver(ResidualPacket(n,inv))
            assert d.packet.size==len(expected)
            evaluated+=d.packet.evaluated; reused+=d.packet.reused; skipped+=d.packet.skipped
            for depth in range(n+1):
                for p in product(range(3),repeat=depth):
                    match={x for x in expected if x[:depth]==p}
                    assert d.count(p)==fresh.count(p)==len(match)
                    got=d.reopen(p); assert (got is not None)==bool(match)
                    if got is not None:
                        assert got[0] in match and tuple(replay(d.packet.generators,got[1],d.packet.zero))==got[0]
                        positives+=1
                    else: absent+=1
                    queries+=1
            assert len(d.images.data)<=d.images.limit
        transfers+=sum(c.transfers for c in d.pool.values() if isinstance(c,CoveredCache))
    print('PASS',cases,'updates;',queries,'prefix comparisons;',positives,'current witnesses;',absent,'empty;',evaluated,'edge evals;',reused,'image hits;',skipped,'old obligations skipped;',transfers,'transferred slices',flush=True)
    # Force exact split and merge with different witnessed normal subspaces.
    # Use fresh completed packets to isolate decomposition from source update.
    n=12; I=np.eye(n,dtype=np.int64); A=I.copy(); A[-1,-1]=2
    gs=[(I,I[i]) for i in range(6)]+[(A,I[6])]
    extra=gs+[(I,I[6])]
    small=ResidualPacket(n,gs,cap=3); large=ResidualPacket(n,extra,cap=1)
    assert small.size==large.size==3**7 and len(small.cosets)==3
    prefix=(2,)*6; requests=[prefix+(t,)+(0,)*5 for t in range(3)]+[prefix]
    d=DynamicReceiver(small)
    for p in requests: assert d.count(p)==PrefixReceiver(small).count(p)
    before=d.constraint_checks; d.install(large)
    for p in requests: assert d.count(p)==PrefixReceiver(large).count(p) and d.reopen(p)
    assert d.constraint_checks==before
    merge_hits=sum(c.transfers for c in d.live.values())
    assert merge_hits==len(requests)
    # Fresh split receiver; old exact keys have never existed in its pool.
    d=DynamicReceiver(large)
    for p in requests:d.count(p)
    before=d.constraint_checks;d.install(small)
    for p in requests:assert d.count(p)==PrefixReceiver(small).count(p) and d.reopen(p)
    assert d.constraint_checks==before
    split_hits=sum(c.transfers for c in d.live.values())
    assert split_hits==len(requests)*3
    print('PASS exact cover merge/split:',merge_hits,split_hits,'transfers; zero raw prefix constraints',flush=True)
    # A noncovered addition must not use old absence evidence.
    n=96;I=np.eye(n,dtype=np.int64);A=I.copy();A[48,48]=2
    gs=[(I,I[i]) for i in range(48)]; new=gs+[(A,I[48])]
    images=EdgeImages(1024);d=DynamicReceiver(LocalPacket(n,gs,cap=1,images=images),images)
    p=(2,)*48+(1,)+(0,)*47
    assert d.reopen(p) is None
    d.update(new,cap=2); assert d.reopen(p)[0]==p
    assert d.packet.seeded==1 and d.packet.skipped==48 and d.packet.evaluated==50
    addition=(d.packet.evaluated,d.packet.reused,d.packet.skipped)
    d.update(gs,cap=1); assert d.reopen(p) is None and d.packet.evaluated==0
    d.update(new,cap=2); assert d.reopen(p)[0]==p and d.packet.evaluated==0
    restored=(d.packet.evaluated,d.packet.reused,d.packet.skipped)
    epoch=d.epoch
    try:d.update(new,cap=1)
    except BudgetExceeded:pass
    else:raise AssertionError('incomplete update accepted')
    assert d.epoch==epoch and d.reopen(p)[0]==p
    print('PASS 96-trit local addition',addition,'restoration',restored,'; budget refused',flush=True)
    # Bounded cache: eviction changes cost, never answers.
    d=DynamicReceiver(LocalPacket(2,[(np.eye(2,dtype=np.int64),np.array([1,0]))]),EdgeImages(1))
    d.update([(np.eye(2,dtype=np.int64),np.array([1,0]))]);assert d.count(())==3 and len(d.images.data)<=1


if __name__=='__main__':main()
