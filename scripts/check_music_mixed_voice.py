"""JMD/DASHI exact finite C12 acquisition and transport controls.
Classical circular transport and k-deck prior art retained."""
from itertools import combinations, permutations, product
from collections import defaultdict
from functools import lru_cache
N=12; MASK=(1<<N)-1
def rot(x,k):
    k%=N
    return ((x<<k)|(x>>(N-k)))&MASK

def canon(x): return min(rot(x,k) for k in range(N))
def corr(x, offsets):
    y=x
    for k in offsets: y &= rot(x,-k)
    return y.bit_count()

def pair(x): return tuple(corr(x,(k,)) for k in range(7))
def cover_search(masks, full, budget):
    # branch on a still-uncovered collision with fewest available separators.
    supports=[tuple(m for m in masks if m>>i&1) for i in range(full.bit_length())]
    calls=0
    @lru_cache(None)
    def solve(rem,k):
        nonlocal calls
        calls+=1
        if not rem: return ()
        if not k: return None
        if max((m&rem).bit_count() for m in masks)*k<rem.bit_count(): return None
        inds=[i for i in range(rem.bit_length()) if rem>>i&1]
        i=min(inds,key=lambda i:len(supports[i]))
        for m in sorted(supports[i],key=lambda m:-(m&rem).bit_count()):
            out=solve(rem&~m,k-1)
            if out is not None:return (m,)+out
        return None
    return solve(full,budget),calls

def transport(a,b):
    assert len(a)==len(b)==12 and sum(a)==sum(b)
    v=0; p=[]
    for x,y in zip(a,b): v+=x-y; p.append(v)
    c=sorted(p)[5]
    flows=tuple(x-c for x in p)
    assert all(flows[i]-flows[i-1]==a[i]-b[i] for i in range(12))
    # Dual witness: sign(flow) on nonzero edges, choose zeros so sum = 0.
    signs=[(x>0)-(x<0) for x in flows]; residual=-sum(signs)
    for i,x in enumerate(flows):
        if not x and residual:
            signs[i]=(residual>0)-(residual<0); residual-=signs[i]
    assert residual==0 and sum(signs)==0
    phi=[0]*12
    for i in range(11): phi[i+1]=phi[i]-signs[i]
    value=sum(abs(x) for x in flows)
    assert all(abs(phi[i]-phi[(i+1)%12])<=1 for i in range(12))
    assert sum(p*(x-y) for p,x,y in zip(phi,a,b))==value
    return value

def main():
    T=sorted({canon(x) for x in range(4096)})
    fibres=defaultdict(list)
    for x in T: fibres[pair(x)].append(x)
    pairs=[p for f in fibres.values() for p in combinations(f,2)]
    assert len(pairs)==189
    triad_pairs=[(x,y) for x,y in pairs if x.bit_count()==3]
    families=[{o for o in combinations(range(1,12),2) if corr(x,o)!=corr(y,o)} for x,y in triad_pairs]
    assert len(families)==7 and all(len(s)==6 for s in families)
    assert len(set.union(*families))==42
    print('PASS seven disjoint cubic separator families, 42 distinct coordinates')
    full=(1<<len(pairs))-1
    queries={}
    for n in range(2,12):
        for offsets in combinations(range(1,12),n):
            values={x:corr(x,offsets) for x in T}
            m=sum(1<<i for i,(x,y) in enumerate(pairs) if values[x]!=values[y])
            if m: queries.setdefault(m,offsets)
    masks=[m for m in queries if not any(m!=v and m&v==m for v in queries)]
    assert len(queries)==253 and len(masks)==163
    print('distinct all-order masks',len(queries),'maximal',len(masks),flush=True)
    for k in range(1,9):
        sol,calls=cover_search(masks,full,k); print('budget',k,'nodes',calls,'solution',None if sol is None else [queries[m] for m in sol],flush=True)
        if sol is not None: break
    assert k==8
    chosen=[queries[m] for m in sol]
    assert len({(pair(x),tuple(corr(x,q) for q in chosen)) for x in T})==352
    # Decoder and transposition coset residual (smallest shift, no duplicates).
    table={(pair(x),tuple(corr(x,q) for q in chosen)):x for x in T}
    for x in range(4096):
        r=table[pair(x),tuple(corr(x,q) for q in chosen)]
        t=next(t for t in range(12) if rot(r,t)==x)
        assert rot(r,t)==x
        assert len({rot(r,k) for k in range(12)})*sum(rot(r,k)==r for k in range(12))==12
    # Exact transport vs independent assignment for all unordered triads.
    triads=list(combinations(range(12),3)); count=0
    for i,a in enumerate(triads):
        A=[int(k in a) for k in range(12)]
        for b in triads[:i+1]:
            B=[int(k in b) for k in range(12)]
            d=transport(A,B)
            expected=min(sum(min((x-y)%12,(y-x)%12) for x,y in zip(a,p)) for p in permutations(b))
            assert d==expected; count+=1
    # Every binary joint cell is recovered from margins and six interior cells.
    for m in range(4096):
        f=[[int(bool(m>>((4*r-3*s)%12)&1)) for s in range(4)] for r in range(3)]
        rows=list(map(sum,f)); cols=[sum(f[r][s] for r in range(3)) for s in range(4)]
        g=[[0]*4 for _ in range(3)]
        for r in (1,2):
            for s in (1,2,3):g[r][s]=f[r][s]
            g[r][0]=rows[r]-sum(g[r])
        for s in range(4):g[0][s]=cols[s]-g[1][s]-g[2][s]
        assert g==f
    print('PASS',count,'triad primal-dual assignment controls; 4096 placement and joint readbacks')
if __name__=='__main__': main()
