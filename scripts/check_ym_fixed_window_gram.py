"""Exact finite spectral controls for physical-window translated Gram tests.
Not a Wilson integration or a proof of the interacting contraction.
"""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def solve(a,b):
    m=[list(row)+[rhs] for row,rhs in zip(a,b)]
    n=len(b)
    for i in range(n):
        k=next(k for k in range(i,n) if m[k][i])
        m[i],m[k]=m[k],m[i]
        d=m[i][i];m[i]=[x/d for x in m[i]]
        for j in range(n):
            if j!=i:
                d=m[j][i];m[j]=[x-d*y for x,y in zip(m[j],m[i])]
    return [row[-1] for row in m]

# Each single finite-period pair has the exact direct-minus-mirror Gram.
# The scalar mirror bound is d/(h+d), h=longest-admitted remaining arc.
for L in range(9,24):
    for t0 in range(1,4):
        for d in range(1,4):
            for W in range(1,5):
                h=L-2*t0-d-2*W
                if L-2*t0-d-4*W<=0:continue
                for q in (F(1,5),F(2,3),F(9,10),F(99,100)):
                    def K(t):return q**t+q**(L-t)
                    for i,j in product(range(W+1),repeat=2):
                        k=i+j
                        J=K(t0+k)-K(t0+k+d)
                        plus=q**t0*(1-q**d)*q**k
                        minus=q**t0*(1-q**d)*q**(L-2*t0-d-k)
                        check(J==plus-minus)
                        check(J>=0)
                        check(minus<=K(t0)*F(d,h+d))
                    # Signed vectors: direct PSD; mirror error controlled by l1 squared.
                    c=[F((-1)**i*(i+1),3) for i in range(W+1)]
                    u=[q**i for i in range(W+1)]; v=[q**(-i) for i in range(W+1)]
                    direct=q**t0*(1-q**d)*dot(c,u)**2
                    mirror=q**(L-t0-d)*(1-q**d)*dot(c,v)**2
                    actual=sum(c[i]*c[j]*(K(t0+i+j)-K(t0+i+j+d)) for i,j in product(range(W+1),repeat=2))
                    check(actual==direct-mirror)
                    check(0<=mirror<=K(t0)*F(d,h+d)*sum(map(abs,c))**2)

# Finite periodic Gram can be indefinite even if every entry is positive.
q=F(1,2); L=20;t0=2;d=1
K=lambda t:q**t+q**(L-t)
J=[[K(t0+i+j)-K(t0+i+j+d) for j in (0,1)] for i in (0,1)]
check(all(v>0 for r in J for v in r));check(J[0][0]*J[1][1]-J[0][1]**2<0)
c=[q,-F(1)];check(sum(c[i]*c[j]*J[i][j] for i,j in product(range(2),repeat=2))<0)

# A fixed physical window can use any finite number of time samples by shrinking
# sample spacing. For finitely many distinct positive transfer ratios, a square
# Vandermonde exactly isolates every spectral atom; all weights may be tiny.
rng=Random(54)
for N in range(1,7):
    for trial in range(30):
        xs=sorted(rng.sample([F(i,31) for i in range(1,31)],N))
        wt=[F(rng.randrange(1,7),10**rng.randrange(1,6)) for _ in xs]
        d=N+1 # same integer physical window W=N-1 in sample units, test shift d
        V=[[x**j for j in range(N)] for x in xs]
        G=[[sum(w*x**(i+j) for x,w in zip(xs,wt)) for j in range(N)] for i in range(N)]
        Gs=[[sum(w*x**(i+j+d) for x,w in zip(xs,wt)) for j in range(N)] for i in range(N)]
        def quad(M,c):return sum(c[i]*M[i][j]*c[j] for i,j in product(range(N),repeat=2))
        for k in range(N):
            c=solve(V,[F(i==k) for i in range(N)])
            check([dot(row,c) for row in V]==[F(i==k) for i in range(N)])
            check(quad(G,c)==wt[k]);check(quad(Gs,c)==wt[k]*xs[k]**d)
        for _ in range(3):
            c=[F(rng.randrange(-4,5),3) for i in xs]
            check(0<=quad(Gs,c)<=xs[-1]**d*quad(G,c))
# A tiny soft component evades every sufficiently loose fixed entrywise bound,
# but not the relative form tested on the exact cancellation of the hard atom.
qhard=F(1,5);qsoft=F(9,10);cap=F(1,2);epsilon=F(1,10**8)
G=[[qhard**(i+j)+epsilon*qsoft**(i+j) for j in range(2)] for i in range(2)]
Gs=[[qhard**(i+j+1)+epsilon*qsoft**(i+j+1) for j in range(2)] for i in range(2)]
check(all(Gs[i][j]<cap*G[i][j] for i,j in product(range(2),repeat=2)))
c=[-qhard,F(1)]
check(sum(c[i]*c[j]*(Gs[i][j]-cap*G[i][j]) for i,j in product(range(2),repeat=2))>0)
print(f'{checks} exact assertions PASS')
