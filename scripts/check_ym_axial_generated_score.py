"""Exact finite regression for full axial score transport; no continuum claim."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(a, b):
    x,y,z,t = a; u,v,w,k = b
    return (x*u-y*v-z*w-t*k, x*v+y*u+z*k-t*w,
            x*w-y*k+z*u+t*v, x*k+y*w-z*v+t*u)


def unit(v):
    s = dot(v,v)
    return ((1-s)/(1+s), *(2*x/(1+s) for x in v))


zero = (0,0,0,0)
def linear(v):
    return {tuple(int(i==j) for i in range(4)): Q(x) for j,x in enumerate(v) if x}


def pmul(a,b):
    c = {}
    for m,x in a.items():
        for n,y in b.items():
            k = tuple(i+j for i,j in zip(m,n))
            c[k] = c.get(k,0)+x*y
    return {k:v for k,v in c.items() if v}


def haar(a):
    # Uniform S^3 = normalized SU(2) Haar, exact even moments.
    ans = Q(0)
    for m,x in a.items():
        if any(i%2 for i in m):
            continue
        num = prod(prod(range(1,i,2)) for i in m)
        den = prod(range(4,4+sum(m),2))
        ans += x*Q(num,den)
    return ans


checks = 0
def check(p):
    global checks
    assert p
    checks += 1

# Actual positive axial path geometry; distinct original first-link pivots.
for side, block in [(4,1),(4,2),(4,4),(6,3),(8,2),(8,4),(8,8)]:
    coarse = side//block
    used = set(); pivots = set()
    for y in product(range(coarse),repeat=4):
        for i in range(4):
            path = [(tuple(block*y[j]+(t if i==j else 0) for j in range(4)),i)
                    for t in range(block)]
            check(len(set(path))==block and not used.intersection(path))
            used.update(path); pivots.add(path[0])
    check(len(pivots)==4*coarse**4 and len(used)==block*len(pivots))
    # Plaquettes and Cauchy-Schwarz incidence constant 4*6.
    incidence = {e:0 for e in pivots}
    for x in product(range(side),repeat=4):
        for i in range(4):
            for j in range(i+1,4):
                xi=tuple((x[k]+(k==i))%side for k in range(4))
                xj=tuple((x[k]+(k==j))%side for k in range(4))
                for e in [(x,i),(xi,j),(xj,i),(x,j)]:
                    if e in incidence:
                        incidence[e]+=1
    check(all(n==6 for n in incidence.values()))

# Group-equivariant lift, including noncommuting path tails.
i=(0,1,0,0)
for n in (1,2,4,8,13):
    links=[unit((Q(k+1,7),Q(2*k+1,11),Q(1,3))) for k in range(n)]
    tail=(1,0,0,0)
    for u in links[1:]: tail=mul(tail,u)
    for t in (Q(1,3),Q(-2,5),Q(3,7)):
        h=unit((t,Q(0),Q(0)))
        check(mul(mul(h,links[0]),tail)==mul(h,mul(links[0],tail)))

# Frozen-complement two collinear links, six plaquettes per link.
# c=6*beta; drop the W-independent factor exp(-2c).
# The two plaquette-staple terms give L dot V, L=(1,0,0,0)+W.
# Compare independently integrated marked derivatives to radial series.
for w in [(Q(-1),Q(0),Q(0),Q(0)),(Q(1),Q(0),Q(0),Q(0)),
          unit((Q(1,3),Q(2,5),Q(-3,7))),unit((Q(2),Q(1),Q(-1)))]:
    L=(1+w[0],*w[1:]); b=mul(i,w); d=tuple(-x for x in w)
    r=dot(L,L); dr=2*dot(L,b); ddr=2*(dot(b,b)+dot(L,d))
    a=linear(L); B=linear(b); D=linear(d); BB=pmul(B,B)
    powers=[{zero:Q(1)}]
    for k in range(12): powers.append(pmul(powers[-1],a))
    for k in range(13):
        P=haar(powers[k])/factorial(k)
        P1=haar(pmul(B,powers[k-1]))/factorial(k-1) if k else Q(0)
        P2=(haar(pmul(D,powers[k-1]))/factorial(k-1) if k else Q(0))
        if k>=2: P2+=haar(pmul(BB,powers[k-2]))/factorial(k-2)
        if k%2:
            check(P==P1==P2==0); continue
        n=k//2; M=haar({(k,0,0,0):Q(1)})/factorial(k)
        check(P==M*r**n)
        check(P1==(M*n*r**(n-1)*dr if n else 0))
        expected=M*n*r**(n-1)*ddr if n else 0
        if n>=2: expected+=M*n*(n-1)*r**(n-2)*dr**2
        check(P2==expected)
    if w[0]==-1:
        # W=-1: conditional tail is Haar; Hessian of -log p = -c^2/4.
        check(haar(B)==0 and haar(D)==0 and haar(BB)==Q(1,4))

print(f'{checks} exact axial geometry, Haar jet and negative-curvature checks PASS')
