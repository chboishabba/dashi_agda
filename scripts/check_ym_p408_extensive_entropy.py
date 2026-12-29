from fractions import Fraction as F
from decimal import Decimal, localcontext
from itertools import product
import random

rng = random.Random(408)
exact = numeric = 0

def ck(x):
    global exact
    assert x
    exact += 1

def nc(x):
    global numeric
    assert x
    numeric += 1

def d(x):
    return Decimal(x.numerator) / Decimal(x.denominator)

def kl(p, q):
    return sum(d(a) * (d(a) / d(b)).ln() for a,b in zip(p,q))

def norm(a):
    z = sum(a)
    return [x/z for x in a]

def mean(p, f):
    return sum(a*b for a,b in zip(p,f))

def cov(p, f, g):
    return mean(p,[a*b for a,b in zip(f,g)])-mean(p,f)*mean(p,g)

# Complete positive law with a genuinely coupled shared separator, conditional
# product interiors and nonconstant positive retained-factor deletion weights.
with localcontext() as ctx:
    ctx.prec = 65
    tol = Decimal('1e-55')
    for _ in range(64):
        ns, nb = 3, 4
        pS = norm([F(rng.randint(1,9)) for s in range(ns)])
        p = [[norm([F(rng.randint(1,9)) for j in range(2)]) for b in range(nb)] for s in range(ns)]
        wB = [F(rng.randint(1,9),10) for s in range(ns)]
        w = [[[F(rng.randint(1,10),10) for j in range(2)] for b in range(nb)] for s in range(ns)]
        zB = [[mean(p[s][b],w[s][b]) for b in range(nb)] for s in range(ns)]
        p1 = [[norm([p[s][b][j]*w[s][b][j] for j in range(2)]) for b in range(nb)] for s in range(ns)]
        from math import prod
        z = sum(pS[s]*wB[s]*prod(zB[s]) for s in range(ns))
        pS1 = [pS[s]*wB[s]*prod(zB[s])/z for s in range(ns)]
        states = [(s,x) for s in range(ns) for x in product(range(2),repeat=nb)]
        mu = [pS[s]*prod(p[s][b][x[b]] for b in range(nb)) for s,x in states]
        W = [wB[s]*prod(w[s][b][x[b]] for b in range(nb)) for s,x in states]
        mu1 = [a*b/z for a,b in zip(mu,W)]
        ck(sum(mu1)==1)
        for (s,x), a in zip(states,mu1):
            ck(a==pS1[s]*prod(p1[s][b][x[b]] for b in range(nb)))
        U0 = -sum(d(a)*d(b).ln() for a,b in zip(mu,W))
        U1 = -sum(d(a)*d(b).ln() for a,b in zip(mu1,W))
        k10, k01 = kl(mu1,mu), kl(mu,mu1)
        c10 = sum(d(pS1[s])*kl(p1[s][b],p[s][b]) for s in range(ns) for b in range(nb))
        c01 = sum(d(pS[s])*kl(p[s][b],p1[s][b]) for s in range(ns) for b in range(nb))
        nc(abs(k10-kl(pS1,pS)-c10)<tol)
        nc(abs(k01-kl(pS,pS1)-c01)<tol)
        nc(abs(k10+k01-(U0-U1))<tol)
        nc(c10<=U0+tol and c01<=U0+tol)
        nc(U1<=U0+tol)
        # Disjoint-cell marks, arbitrary nonconstant dependence on the separator.
        f = [[F(rng.randint(-5,5)) for j in range(2)] for s in range(ns)]
        g = [[F(rng.randint(-5,5)) for j in range(2)] for s in range(ns)]
        mf0=[mean(p[s][0],f[s]) for s in range(ns)]
        mf1=[mean(p1[s][0],f[s]) for s in range(ns)]
        mg0=[mean(p[s][1],g[s]) for s in range(ns)]
        mg1=[mean(p1[s][1],g[s]) for s in range(ns)]
        FF=[f[s][x[0]] for s,x in states]; GG=[g[s][x[1]] for s,x in states]
        ck(cov(mu1,FF,GG)==cov(pS1,mf1,mg1))
        ck(cov(mu,FF,GG)==cov(pS,mf0,mg0))
        Ef=mean(pS1,[(a-b)**2 for a,b in zip(mf1,mf0)])
        Eg=mean(pS1,[(a-b)**2 for a,b in zip(mg1,mg0)])
        Bf=max(abs(v) for row in f for v in row); Bg=max(abs(v) for row in g for v in row)
        kf=sum(d(pS1[s])*kl(p1[s][0],p[s][0]) for s in range(ns))
        kg=sum(d(pS1[s])*kl(p1[s][1],p[s][1]) for s in range(ns))
        nc(d(Ef)<=2*d(Bf**2)*kf+tol)
        nc(d(Eg)<=2*d(Bg**2)*kg+tol)
        err=abs(cov(pS1,mf1,mg1)-cov(pS1,mf0,mg0))
        # square the nonnegative comparison without using irrational arithmetic
        x,y=Bg**2*Ef,Bf**2*Eg
        ck(max(F(0),err**2-x-y)**2<=4*x*y)

# Exact translation averaging: each anchor samples every cell in proportion
# to the number of its base sites. Include arbitrary unequal cell costs.
for n,d0 in [(12,3),(12,4),(15,3),(16,4)]:
    # 2D projection for incidence; Cartesian counting is identical in four dimensions.
    sites=list(product(range(n),repeat=2)); cells=list(product(range(n//d0),repeat=2))
    cost={b:F(rng.randint(0,9),7) for b in cells}
    cell=lambda x:tuple(t//d0 for t in x)
    for anchor in [(0,0),(1,2),(n-1,n-1)]:
        s=sum(cost[cell(tuple((x-y)%n for x,y in zip(anchor,g)))] for g in sites)/len(sites)
        ck(s==F(d0*d0,len(sites))*sum(cost.values()))
    supports=[[(0,0),(1,0)],[(n-1,n-1),(0,0),(1,1)],[(1,2),(n//2,n//2)]]
    for supp in supports:
        lhs=sum(sum(cost[b] for b in {cell(tuple((x-y)%n for x,y in zip(a,g))) for a in supp}) for g in sites)/len(sites)
        ck(lhs<=F(len(supp)*d0*d0,len(sites))*sum(cost.values()))

# Latent outer response: small entropy per factor does not imply small outer covariance.
# All conditional shapes agree; a spatially extensive positive tilt selects one outer sector.
for n in [4,16,64,256]:
    k=int(n**0.5)
    W=(F(k,k+1))**n
    p=F(1,2); q=W/(1+W)
    ck(q<p)
    if n>=64: ck(q*(1-q)<F(1,20))
    ck(p*(1-p)==F(1,4))

print(f'PASS {exact} exact rational assertions; {numeric} 65-digit entropy diagnostics')
