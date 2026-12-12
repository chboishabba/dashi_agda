"""Exact finite controls for endpoint-scaled B2 and connected-tail screening.
No continuous Wilson integration or uniform physical gap estimate.
"""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

n=0
def check(x):
    global n
    assert x
    n+=1

# Endpoint reference epsilon=k D: at isotropy the relative loss is x=E/D.
k=Q(1,16); r=Q(1,4); r0=Q(1,2)
delta=(r*(1+k)-k)/(1-r/4)
check(delta==Q(13,60))
for i in range(401):
    x=Q(i,100)
    R=(x+k)/(1+x/4+k)
    check((R>=r)==(x>=delta))
for eps in (Q(1,100),Q(1,16),Q(1),Q(3)):
    for E in (Q(0),Q(1,30),Q(1),Q(3)):
        for M in (Q(0),Q(1,30),Q(1),Q(3)):
            R=(E+eps)/(M+eps)
            if R<=r0: check(M>=(1/r0-1)*eps)
            if R<=r: check(M>=(1/r-1)*eps)

# Connected sets counted by depth-first walks on finite cycle/grid graphs.
for N in (5,6,7,8):
    for chord in (False,True):
        adj=[{(i-1)%N,(i+1)%N} for i in range(N)]
        if chord:
            adj[0].add(2);adj[2].add(0)
        deg=max(map(len,adj))
        for size in range(1,N+1):
            count=0
            for J in combinations(range(N),size):
                J=set(J);seen={min(J)};front=list(seen)
                while front:
                    v=front.pop()
                    for u in adj[v]&J-seen:
                        seen.add(u);front.append(u)
                count+=seen==J
            check(count<=N*deg**(2*(size-1)))

# Actual signed half-path functional can be bounded on bad events even
# when its numerator changes sign; use exact finite probability fixtures.
rng=Random(369)
for _ in range(256):
    w=[Q(rng.randint(1,10)) for _ in range(8)]
    groups=[list(range(4)),list(range(4,8))]
    F=[Q(rng.randint(-8,8),3) for _ in w]
    A=[Q(rng.randint(-7,7)) for _ in w]
    bad=[rng.randrange(2) for _ in w];eps=Q(1,100)
    Z=sum(w)**2  # replaced by exact reflected partition below
    L=[sum(w[i] for i in g) for g in groups];Z=sum(l*l for l in L)
    p=[w[i]*L[i//4]/Z for i in range(8)]
    f=[sum(w[i]*F[i] for i in g)/l for g,l in zip(groups,L)]
    Nf=sum(p[i]*f[i//4]**2 for i in range(8))
    g=[(f[i//4]*F[i]+eps)/(Nf+eps) for i in range(8)]
    check(sum(p[i]*g[i] for i in range(8))==1)
    response=sum(p[i]*g[i]*A[i]*bad[i] for i in range(8))
    B=max(map(abs,F));S=max(map(abs,A));prob=sum(p[i]*bad[i] for i in range(8))
    check(abs(response)<=(B*B+eps)*S*prob/eps)
    check(all(abs(x)<= (B*B+eps)/eps for x in g))
print('PASS',n,'exact rational/integer controls; no physical loss lower bound')
