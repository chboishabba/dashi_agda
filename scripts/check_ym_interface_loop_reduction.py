#!/usr/bin/env python3
"""Exact Q8 interface path, loop and signed core controls; not a Wilson gap."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def inv(a):return (a[0],-a[1],-a[2],-a[3])
G=tuple(tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (1,-1))
I,A,B,C=G[0],G[2],G[4],G[6]
idx={g:i for i,g in enumerate(G)}
M=[[idx[mul(a,b)] for b in G] for a in G]
J=[idx[inv(a)] for a in G]
N=len(G)
raw=[Q(2)**g[0] for g in G]; k=[v*N/sum(raw) for v in raw]

def conv(f,g):return [sum(f[y]*g[M[J[y]][x]] for y in range(N))/N for x in range(N)]
def edge(a,b,u,v,ker):return ker[M[M[M[a][v]][J[b]]][J[u]]]
def pathprod(xs):
    z=0
    for x in xs:z=M[z][x]
    return z

def path_integral(aa,bb,u,v,ker):
    p=[Q(int(i==u)) for i in range(N)]
    for a,b in zip(aa,bb):
        p=[sum(p[i]*edge(a,b,i,j,ker) for i in range(N))/N for j in range(N)]
    return N*p[v]


def run():
    checks=0
    ks={1:k}; q=Q(3,17); norm2=sum(v*v for v in k)/N
    for l in range(2,10):
        ks[l]=conv(ks[l-1],k)
        assert sum(ks[l])==N;checks+=1
        assert max(abs(v-1) for v in ks[l])<=(norm2-1)*q**(l-2);checks+=1
    for l in range(1,7):
        aa=[(3*i+2)%N for i in range(l)];bb=[(5*i+4)%N for i in range(l)]
        ap,bp=pathprod(aa),pathprod(bb)
        for u,v in product(range(N),repeat=2):
            assert path_integral(aa,bb,u,v,k)==edge(ap,bp,u,v,ks[l]);checks+=1
        # A closed path averages only the remaining root conjugation.
        direct=sum(path_integral(aa,bb,h,h,k) for h in range(N))/N
        assert direct==sum(edge(ap,bp,h,h,ks[l]) for h in range(N))/N;checks+=1
        if l>=2:
            f=[x-1 for x in k]
            assert sum(path_integral(aa,bb,h,h,f) for h in range(N))/N==direct-1;checks+=1
    # Arbitrary graph: signed expansion leaves only subgraphs with no leaves.
    # Two triangles meeting at a vertex, and a pendant edge. Q8 finite integral
    # uses leaf elimination directly to avoid exponential enumeration of pendant data.
    edges=[(0,1,2,4),(1,2,4,6),(2,0,6,2),(0,3,4,2),(3,4,2,6),(4,0,6,4)]
    def weight(mask,h):
        v=Q(1)
        for i,(u,w,a,b) in enumerate(edges):
            if mask>>i&1:v*=edge(a,b,h[u],h[w],k)-1
        return v
    # For every subset, check leaf rule by exact contraction of one leaf.
    for mask in range(1<<len(edges)):
        deg=[0]*5
        for i,(u,v,a,b) in enumerate(edges):
            if mask>>i&1:deg[u]+=1;deg[v]+=1
        if 1 in deg:
            v=deg.index(1);i=next(i for i,e in enumerate(edges) if mask>>i&1 and v in e[:2]);u,w,a,b=edges[i]
            for h in range(N):
                assert sum((edge(a,b,x,h,k) if v==u else edge(a,b,h,x,k))-1 for x in range(N))==0;checks+=1
    # Figure-eight joint root measure: keep articulation coupling, no fake product.
    aa=[e[2] for e in edges[:3]];bb=[e[3] for e in edges[:3]]
    cc=[e[2] for e in edges[3:]];dd=[e[3] for e in edges[3:]]
    for h in range(N):
        assert path_integral(aa,bb,h,h,k)==edge(pathprod(aa),pathprod(bb),h,h,ks[3]);checks+=1
        assert path_integral(cc,dd,h,h,k)==edge(pathprod(cc),pathprod(dd),h,h,ks[3]);checks+=1
    # Positive near-uniform factor gives a local cross-ratio bound with arbitrary exterior.
    for a,b,c,d in product((Q(7,8),Q(1),Q(9,8)),repeat=4):
        ratio=a*b/(c*d)
        assert Q(49,81)<=ratio<=Q(81,49);checks+=1
        assert abs((ratio-1)/(ratio+1))<=Q(16,65);checks+=1
    print(f'{checks} exact assertions PASS')

if __name__=='__main__':run()
