"""TG153: exact ground-state bilinear split and finite row-score form controls.
No Wilson integration or physical gap test.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

checks=0

def check(x):
    global checks
    assert x
    checks+=1

# Finite Laurent polynomials; d is z*d/dz, so physical circle derivatives
# are i*d and the product of two derivatives carries an overall minus sign.
def add(*ps):
    r={}
    for p in ps:
        for n,c in p.items(): r[n]=r.get(n,0)+c
    return {n:c for n,c in r.items() if c}
def scale(p,s): return {n:c*s for n,c in p.items() if c*s}
def mul(*ps):
    r={0:1}
    for p in ps:
        t={}
        for i,a in r.items():
            for j,b in p.items(): t[i+j]=t.get(i+j,0)+a*b
        r={n:c for n,c in t.items() if c}
    return r
def d(p): return {n:n*c for n,c in p.items() if n*c}
def ct(p): return p.get(0,0)
rng=Random(153)
for _ in range(120):
    psi={0:10,1:1,-1:1,2:rng.choice((-1,0,1))}
    psi[-2]=psi[2]  # strictly positive real trigonometric polynomial
    h={0:rng.randint(-3,3),1:rng.randint(-2,2),-1:0,2:rng.randint(-2,2),-2:0}
    h[-1]=h[1]; h[-2]=h[2]
    f={k:rng.randint(-3,3) for k in range(-3,4)}
    g={k:rng.randint(-3,3) for k in range(-3,4)}
    # Use algebraic bilinear version, valid also for complex test polynomials.
    left=ct(mul(d(mul(psi,f)),h,d(mul(psi,g))))
    remainder=ct(mul(psi,psi,h,d(f),d(g)))
    potential=ct(scale(mul(psi,d(mul(h,d(psi))),f,g),-1))
    check(left==remainder+potential)
    check(ct(mul(psi,psi,h,d({0:1}),d(g)))==0)
    check(ct(d(mul(psi,h,d(psi),f,g)))==0)

# Exact reversible positive row fixtures with nonuniform stationary weight.
def inner(pi,u,v): return sum(p*x*y for p,x,y in zip(pi,u,v))
def mv(A,v): return tuple(sum(a*b for a,b in zip(row,v)) for row in A)
def dot(u,v): return sum(a*b for a,b in zip(u,v))
for seed in range(12):
    n=4
    pi=tuple(F(k+1+seed%3,sum(i+1+seed%3 for i in range(n))) for k in range(n))
    # Reversible independent redraw plus reversible nearest-pair heatbath.
    P=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        j=i^1
        P[i][i]=pi[i]/(pi[i]+pi[j]);P[i][j]=pi[j]/(pi[i]+pi[j])
    T=tuple(tuple(F(i==j,2)+P[i][j]/4+pi[j]/4 for j in range(n)) for i in range(n))
    check(all(sum(row)==1 for row in T))
    check(all(pi[i]*T[i][j]==pi[j]*T[j][i] for i,j in product(range(n),repeat=2)))
    score=tuple(tuple(tuple(F(rng.randint(-3,3),3) for _ in range(2)) for _ in range(n)) for _ in range(n))
    H=tuple(((F(2),F((-1)**x)),(F((-1)**x),F(-1))) for x in range(n))
    # |H|op <= 3; |score|^2 <= 2, so form constant 6.
    smean=tuple(tuple(sum(T[x][y]*score[x][y][k] for y in range(n)) for k in range(2)) for x in range(n))
    def grad(f):
        return tuple(tuple(sum(T[x][y]*(score[x][y][k]-smean[x][k])*f[y] for y in range(n)) for k in range(2)) for x in range(n))
    def loss(f): return inner(pi,f,f)-inner(pi,mv(T,f),mv(T,f))
    def form(f,g): return sum(pi[x]*dot(u,mv(H[x],v)) for x,(u,v) in enumerate(zip(grad(f),grad(g))))
    one=(1,)*n
    check(all(x==(0,0) for x in grad(one)))
    for f in product(range(-1,2),repeat=n):
        gf=grad(f);tf=mv(T,f)
        for x in range(n):
            var=sum(T[x][y]*(f[y]-tf[x])**2 for y in range(n))
            check(dot(gf[x],gf[x])<=2*var)
        check(loss(f)>=0)
        check(sum(pi[x]*dot(gf[x],gf[x]) for x in range(n))<=2*loss(f))
        check(form(f,one)==form(one,f)==0)
        for g in (tuple(reversed(f)),tuple(rng.randint(-2,2) for _ in range(n))):
            check(form(f,g)==form(g,f))
            check(form(f,g)**2<=36*loss(f)*loss(g))

# Spectral-padding guard: absolute excitation losses do not measure a ratio gap.
for n in range(2,60):
    lam=F(n-1,n);mu=lam
    check((1-lam**2)*(1-mu**2)>0 and (lam-mu)**2==0)
print(f'{checks} exact rational/Laurent assertions PASS')
