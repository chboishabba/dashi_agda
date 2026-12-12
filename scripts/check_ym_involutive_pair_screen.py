"""Actual SU2 noncentral pair-exchange screening, exact rational controls."""
from itertools import combinations,product
from random import Random
from fractions import Fraction as Q
from check_ym_block_forest_charge import qmul,inv,norm2,ONE,G,add

I=(Q(0),Q(1),Q(0),Q(0))
J=(Q(0),Q(0),Q(1),Q(0))
K=(Q(0),Q(0),Q(0),Q(1))
PURE=(I,J,K,(Q(0),Q(3,5),Q(4,5),Q(0)))


def gauge(a,g,h):return qmul(qmul(g,a),inv(h))


def loop(U,face):
    p=ONE
    for e,sgn in face:p=qmul(p,U[e] if sgn==1 else inv(U[e]))
    return p


def faces():
    zero=(0,)*4
    for i,j in combinations(range(4),2):
        for s,t in product((-1,1),repeat=2):
            p=zero;word=[]
            for a,b in ((i,s),(j,t),(i,-s),(j,-t)):
                q=add(p,a,b);word.append(((p if b==1 else q,a),b));p=q
            yield word


def main():
    fs=list(faces());E={e for f in fs for e,_ in f};zero=(0,)*4
    def ends(e):x,i=e;return x,add(x,i)
    def root(x):return J if x==zero else I
    A={e:ONE for e in E};B={e:gauge(A[e],*(root(x) for x in ends(e))) for e in E}
    active=sorted(e for e in E if A[e]!=B[e]);assert len(active)==8 and len(fs)==24;n=1
    graph={e:set() for e in active}
    for f in fs:
        es=[e for e,_ in f if e in active];assert len(es)==2;n+=1
        e,h=es;graph[e].add(h);graph[h].add(e)
        for s,t in product((0,1),repeat=2):
            C=dict(A);D=dict(B);C[e],D[e]=(B[e],A[e]) if s else (A[e],B[e]);C[h],D[h]=(B[h],A[h]) if t else (A[h],B[h]);
            assert loop(C,f)[0]+loop(D,f)[0]==1+(-1)**(s+t);n+=1
    seen={active[0]}
    for _ in active:seen|=set.union(*(graph[e] for e in seen))
    assert seen==set(active);n+=1
    for bits in product((0,1),repeat=8):
        C=dict(A);D=dict(B)
        for e,s in zip(active,bits):
            if s:C[e],D[e]=B[e],A[e]
        for e in E:assert gauge(C[e],*(root(x) for x in ends(e)))==D[e];n+=1
        for f in fs:assert loop(C,f)[0]==loop(D,f)[0];n+=1
    rng=Random(369);vertices={x for e in E for x in ends(e)}
    for _ in range(24):
        g={x:rng.choice(PURE) for x in vertices};A={e:rng.choice(G) for e in E};B={e:gauge(A[e],*(g[x] for x in ends(e))) for e in E}
        for _ in range(4):
            C,D=dict(A),dict(B)
            for e in E:
                if rng.randrange(2):C[e],D[e]=B[e],A[e]
                assert gauge(C[e],*(g[x] for x in ends(e)))==D[e];n+=1
            for f in fs:assert loop(C,f)[0]==loop(D,f)[0];n+=1
    # General gauges need not interchange arbitrary hybrids. One loop with
    # A holonomy g, B its gauge transform by g at base, swapping one of
    # the two incident links yields traces Re(g^2) and 1, respectively.
    f=fs[0];A={e:ONE for e,_ in f};g=G[1]
    e,sgn=f[0];A[e]=g if sgn==1 else inv(g)
    H=lambda x:g if x==zero else ONE
    B={e:gauge(A[e],*(H(x) for x in ends(e))) for e in A}
    C=dict(A);D=dict(B);C[e],D[e]=B[e],A[e]
    assert loop(A,f)[0]==loop(B,f)[0] and loop(C,f)[0]!=loop(D,f)[0];n+=1
    # Near exchange: for any g and any pair, loop trace error is bounded
    # by number of occurrences times sum of squared actual edge errors.
    for _ in range(100):
        f=rng.choice(fs);E0={e for e,_ in f};g={x:rng.choice(G) for e in E0 for x in ends(e)}
        A={e:rng.choice(G) for e in E0};B={e:rng.choice(G) for e in E0};C,D=dict(A),dict(B)
        for e in E0:
            if rng.randrange(2):C[e],D[e]=B[e],A[e]
        cap=sum(max(norm2(B[e],gauge(A[e],*(g[x] for x in ends(e)))),norm2(A[e],gauge(B[e],*(g[x] for x in ends(e))))) for e,_ in f)
        assert (loop(C,f)[0]-loop(D,f)[0])**2<=len(f)*cap;n+=1
    print(n,'exact noncentral exchange / near-screening assertions PASS')

if __name__=='__main__':main()
