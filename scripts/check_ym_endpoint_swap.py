from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from random import Random

G = tuple(permutations(range(3)))
e = (0, 1, 2)
def mul(a,b): return tuple(a[b[i]] for i in range(3))
def inv(a): return tuple(a.index(i) for i in range(3))
def hol(a,b,c,d): return mul(mul(mul(a,b),inv(c)),inv(d))
checks=0
# A non-Abelian plaquette model with gauge invariant action.
for k in (1,2,5,11,31):
    raw={x: k if hol(*x)==e else 1 for x in product(G,repeat=4)}
    Z=sum(raw.values())
    for i in range(4):
        for g in G:
            assert sum(w for x,w in raw.items() if x[i]==g)*6==Z
            checks+=1
    flat=sum(w for x,w in raw.items() if hol(*x)==e)
    # Replacement of one link by an independent Haar link.
    for i in range(4):
        count=0
        for x,w in raw.items():
            n=0
            for g in G:
                y=list(x); y[i]=g
                n+=hol(*y)==e
            assert n==1
            count+=w*n; checks+=1
        assert count==Z; checks+=1
    q=1-Q(flat,Z); p=Q(1,6)
    for m in range(1,21):
        r=(m+1)//2
        prob1=sum(Q(comb(m,i))*p**i*(1-p)**(m-i) for i in range(r,m+1))
        prob0=sum(Q(comb(m,i))*q**i*(1-q)**(m-i) for i in range(m-r+1,m+1))
        assert prob1<=2**m*p**r
        assert prob0<=2**m*q**(m-r+1)
        checks+=2
# Posterior-disagreement weighted moment bound for arbitrary correlated cosets.
rng=Random(20399)
for n in (2,4,8,16):
    for _ in range(100):
        w=[Q(rng.randint(1,100)) for i in range(n)]
        w=[x/sum(w) for x in w]
        f=[Q(rng.randint(-10,10)) for i in range(n)]
        for mask in (1,n-1):
            # one involutive exchange, exact posterior projection
            pf=[(w[i]*f[i]+w[i^mask]*f[i^mask])/(w[i]+w[i^mask]) for i in range(n)]
            err=sum(w[i]*(f[i]-pf[i])**2 for i in range(n))
            rhs=2*sum(w[i]*f[i]**2*w[i^mask]/(w[i]+w[i^mask]) for i in range(n))
            exact=sum(w[i]*w[i^mask]*(f[i]-f[i^mask])**2/(w[i]+w[i^mask]) for i in range(n))/2
            assert err==exact and err<=rhs
            checks+=2
        mean=sum(x*y for x,y in zip(w,f))
        err=sum(w[i]*(f[i]-mean)**2 for i in range(n))
        rhs=2*sum(w[i]*f[i]**2*(1-w[i]) for i in range(n))
        assert err<=rhs; checks+=1
# Endpoint affinity equals the reduced density purity on a 2x2 slice.
for _ in range(100):
    k=[[Q(rng.randint(1,9)) for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(i): k[i][j]=k[j][i]
    r=[[sum(k[i][z]*k[j][z] for z in range(4)) for j in range(4)] for i in range(4)]
    Z=sum(r[i][i] for i in range(4))
    red=[[sum(r[2*a+b][2*c+b] for b in range(2))/Z for c in range(2)] for a in range(2)]
    aff=Q(0)
    for x,y in product(range(4),repeat=2):
        xx=2*(y//2)+x%2; yy=2*(x//2)+y%2
        aff+=r[x][xx]*r[y][yy]/Z**2
    assert aff==sum(red[a][b]*red[b][a] for a,b in product(range(2),repeat=2))
    checks+=1
print(f'{checks} exact assertions PASS')
