"""Section74: exact complete-wire evaluation and source-relative affine patch.
Finite reference, not a native kernel proof or a universal time lower bound.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random
from math import prod
import json


def basis(vectors):
    B = {}
    for x in vectors:
        while x:
            j = x.bit_length()-1
            if j in B: x ^= B[j]
            else: B[j] = x; break
    return B


def affine_patch(F, width, seed):
    """Exact affine-factor admission, never accept a mere affine hull."""
    if not F: return None
    a = min(F); B = basis(x^a for x in F)
    if len(F) != 1 << len(B): return None
    # Reduce seed^a by direction basis. Retained pivot complement has <=codim bits.
    e = seed^a
    for j in sorted(B, reverse=True):
        if e >> j & 1: e ^= B[j]
    y = seed^e
    assert y in F and e.bit_count() <= width-len(B)
    return y, width-len(B)


def patch_product(owned, factors, seed, N):
    assert sorted(i for I in owned for i in I) == list(range(N))
    y = seed; charge = 0
    for I,F in zip(owned,factors):
        local = sum(((seed>>i)&1)<<j for j,i in enumerate(I))
        ans = affine_patch(F,len(I),local)
        if ans is None: return None
        v,d = ans; charge += d
        for j,i in enumerate(I):
            if ((v^local)>>j)&1: y ^= 1<<i
    assert (y^seed).bit_count()<=charge
    return y,charge


def circuit(n, seedkind, flips):
    """B2 gates, free constants and input nodes, same encoding as oracle merge."""
    G=[]
    def gate(a,b,op): G.append((a,b,op)); return n+1+len(G)
    y=seedkind
    for i in flips:
        terms=[j+2 if i>>j&1 else gate(j+2,j+2,3) for j in range(n)]
        p=terms[0] if terms else 1
        for a in terms[1:]: p=gate(p,a,8)
        y=gate(y,p,6)
    assert len(G)<=2*n*len(flips)
    return G,y


def wire(k,l,C):
    edges=list(combinations(range(k),2)); ends=[(a,b) for a in range(k) for b in range(k) if a!=b]
    pos={e:i for i,e in enumerate(ends)}; mask=(1<<l)-1
    def pack(x,I): return sum(((x>>(pos[e]*l))&mask)<<(j*l) for j,e in enumerate(I))
    support=[]
    for lab in product(range(1<<l),repeat=len(edges)):
        support.append(sum(v<< (pos[e]*l) for (a,b),v in zip(edges,lab) for e in ((a,b),(b,a))))
    assert len(set(support))==len(support)
    if len(ends)*l<=12:
        actual={x for x in range(1<<(len(ends)*l)) if all(((x>>(pos[a,b]*l))^(x>>(pos[b,a]*l)))&mask==0 for a,b in edges)}
        assert actual==set(support); C['full_cube_points']+=1<<(len(ends)*l)
    for s in range(1,k):
        if not k<=3*s<=2*k: continue
        for I in combinations(range(k),s):
            left=[e for e in ends if e[0] in I]; right=[e for e in ends if e[0] not in I]
            rows=defaultdict(set)
            for x in support: rows[pack(x,left)].add(pack(x,right))
            distinct={frozenset(v) for v in rows.values()}; used=set()
            for v in distinct: assert not used.intersection(v); used.update(v)
            assert len(distinct)==1<<(l*s*(k-s)); C['balanced_rank_checks']+=1
    C['wire_support_points']+=len(support)


def main():
    from check_pnp_mcsp_oracle_merge_20261130 import evaluate
    from check_pnp_element_distinctness_20261130 import run,encode
    from check_pnp_ed_snapshot_capacity_20261130 import describe,verify
    C=Counter(); rng=Random(369)
    for k,l in ((2,1),(3,1),(3,2),(4,1),(4,2),(5,1),(6,1)): wire(k,l,C)
    for w in range(1,4):
        for mask in range(1<<(1<<w)):
            F={i for i in range(1<<w) if mask>>i&1}
            exact=bool(F) and all(a^b^c in F for a,b,c in product(F,repeat=3))
            for seed in range(1<<w):
                ans=affine_patch(F,w,seed); assert (ans is not None)==exact; C['affine_admission_checks']+=1
    for n in range(1,5):
        N=1<<n
        for _ in range(80):
            I=list(range(N)); rng.shuffle(I); owned=[I[j:j+3] for j in range(0,N,3)]; factors=[]
            for K in owned:
                a=rng.randrange(1<<len(K)); F={a}
                for _ in range(rng.randrange(len(K)+1)):
                    b=rng.randrange(1<<len(K)); F|={x^b for x in F}
                factors.append(F)
            seedkind=rng.randrange(n+2); seed=sum(evaluate(n,([],seedkind),i)<<i for i in range(N))
            y,d=patch_product(owned,factors,seed,N); flips=[i for i in range(N) if (y^seed)>>i&1]
            code=circuit(n,seedkind,flips)
            assert all(evaluate(n,code,i)==(y>>i&1) for i in range(N))
            assert len(code[0])<=2*n*d; C['patch_circuits']+=1; C['circuit_points']+=N
    # Original fixed-cap ED donor, rejection labels; all word values, no invented trace.
    for m,w in ((2,1),(3,2),(4,2)):
        U=list(product(range(1<<w),repeat=m)); runs={x:run(encode(x,w)) for x in U}; cap=max(len(t) for _,t in runs.values())+1
        labels={}
        for x,(yes,t) in runs.items():
            if not yes:
                for b in (2,4,cap):
                    L=describe(x,w,t,cap,b); labels.setdefault(repr(L),L)
        for L in labels.values():
            hits=[x for x,(yes,_) in runs.items() if verify(x,w,L)]
            assert hits and all(not runs[x][0] for x in hits); C['original_rejection_labels']+=1; C['original_candidate_replays']+=len(U)
            owned=[tuple(i*w+j for i in I for j in range(w)) for I in L['assigned'].values()]
            owned += [tuple(i*w+j for j in range(w)) for i in L['exceptional']]
            bits=[sum(v<<(i*w) for i,v in enumerate(x)) for x in hits]
            factors=[{sum(((x>>i)&1)<<j for j,i in enumerate(I)) for x in bits} for I in owned]
            assert prod(map(len,factors))==len(bits)
            ans=patch_product(owned,factors,0,m*w)
            if ans is None: C['nonaffine_labels']+=1; continue
            y,d=ans; x=tuple((y>>(i*w))&((1<<w)-1) for i in range(m))
            assert verify(x,w,L) and not run(encode(x,w))[0]; C['reopened_affine_labels']+=1; C['affine_codim_sum']+=d; C['patch_weight_sum']+=y.bit_count()
    print(json.dumps(dict(status='PASS',stats=dict(C)),sort_keys=True))


if __name__=='__main__': main()
