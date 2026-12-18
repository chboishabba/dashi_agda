"""Original mixed lift-column pairing and independent parity-batch controls.
The transpose references are finite original-column probes, not a full solve.
"""
from itertools import product
from random import Random
from types import SimpleNamespace
from check_monic_fm_bar import add
from check_monic_fm_fibres import Mixed,clean,diff,restrict,lift,grade,shapes,nondegenerate
from check_monic_fm_mixed_batch import lifted_rstar,parity_pair,transpose
from check_monic_fm_persistent import dot,tidy


def original_lift_check():
    rng=Random(369);checks=charged=0
    for M,G,h in ((25,5,5),(125,25,5),(125,5,25)):
        if G%h:continue
        X=Mixed(M,G,h);S,H=X.S,X.H
        keys=[]
        # Pull all high directions used by these actual source columns,
        # including the tail homotopy images. No substitute FM matrix.
        for n,s,I,a in shapes(S,G,1):
            if n>1:continue
            A=S.chart(G,n);e=tuple(rng.randrange(min(m,3)) for m in A.m);k=(n,s,(I,e,a))
            if nondegenerate(S,n,k[2]):keys.append(k)
            if len(keys)>=32:break
        lowcols={k:diff(H,G,{k:1}) for k in keys}
        lifted={k:restrict(H,G,h,lift(S,H,G,{k:1})) for k in keys}
        high=set(keys)
        for D in lowcols.values():
            high.update((n,0,k) for n,s,k in D if s==1 and grade(k)>=S.J)
        R={k:restrict(H,G,h,{k:1}) for k in high}
        def rstar(g,h,d,F):return tidy({k:dot(V,F,X.h) for k,V in R.items()},X.h)
        def dstar(g,d,F):return tidy({k:dot(V,F,X.h) for k,V in lowcols.items()},X.h)
        P=SimpleNamespace(H=SimpleNamespace(rstar=rstar,dstar=dstar))
        rows=sorted({j for V in R.values() for j in V},key=repr);assert rows
        for _ in range(16):
            F={r:rng.randrange(X.M) for r in rng.sample(rows,min(12,len(rows)))}
            F=clean(H,F);y=rstar(G,h,1,F)
            charge=any(s==0 and grade(k)>=S.J for n,s,k in y);charged+=charge
            got=lifted_rstar(X,P,F);want=tidy({k:dot(V,F,X.h) for k,V in lifted.items()},X.h)
            assert got==want,(M,G,h,got,want);checks+=len(keys)
        # Deterministically target every nonzero high-tail restriction image.
        for k,V in R.items():
            if k[1]!=0 or grade(k[2])<S.J or not V:continue
            j=next(iter(V));F={j:1};got=lifted_rstar(X,P,F)
            assert got==tidy({k:dot(V,F,X.h) for k,V in lifted.items()},X.h);checks+=len(keys);charged+=1
        assert not lifted_rstar(X,P,{rows[0]:X.h});checks+=1
        print('original mixed chart',M,G,h,'source probes',len(keys),'high probes',len(high),'checks',checks,'charged',charged,flush=True)
    assert charged
    print('PASS',checks,'actual original mixed lift-column pairings;',charged,'nonzero tail-charge probes')


def parity_check():
    rng=Random(369);stats={};checks=0
    for m in (5,25,125):
        def rev(F):return tidy({-k:v for k,v in F.items()},m)
        A={(i,j):rng.randrange(m) for i,j in product(range(-2,3),repeat=2)}
        def pull(F):return tidy({i:sum(A[i,j]*v for j,v in F.items()) for i in range(-2,3)},m)
        for _ in range(100):
            F=tidy({i:rng.randrange(m) for i in range(-2,3)},m)
            for V in (F,tidy(add(F,rev(F)),m),tidy(add(F,rev(F),-1),m),{}):
                r,s=parity_pair(V,rev,pull,m,stats)
                assert r==pull(V) and s==pull(rev(V));checks+=2
    assert stats['odd_reuse'] and stats['even_reuse'] and stats['mixed_parity'] and stats['zero_restrictions']
    print('PASS',checks,'parity-batched pullback checks',stats)

if __name__=='__main__':parity_check();original_lift_check()
