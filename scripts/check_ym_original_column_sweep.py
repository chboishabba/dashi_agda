"""TG161: exact finite projection, collar and massive Gaussian controls."""
from fractions import Fraction as Q
from itertools import product
from random import Random
import sympy as s

rng = Random(161)
checks = 0

def check(p):
    global checks
    assert p
    checks += 1

states = list(product(range(2), repeat=4))
N = len(states)

def inner(f, g, w):
    return sum(w[i]*f[i]*g[i] for i in range(N))

def apply(f, P):
    return [sum(P[i][j]*f[j] for j in range(N)) for i in range(N)]

def projection(w, removed):
    keys = [tuple(x[i] for i in range(4) if i not in removed) for x in states]
    z = [sum(w[j] for j in range(N) if keys[j] == keys[i]) for i in range(N)]
    return [[w[j]/z[i] if keys[i] == keys[j] else Q(0) for j in range(N)] for i in range(N)]

# Positive full-support original law; the overlapping conditional operations
# are all computed against this one law, not successively modified marginals.
for trial in range(12):
    w = [Q(rng.randrange(1, 10)) for _ in states]
    z = sum(w); w = [x/z for x in w]
    Ps = [projection(w, {0,1}), projection(w, {1,2}), projection(w, {2,3})]
    P = [[sum(A[i][j] for A in Ps)/len(Ps) for j in range(N)] for i in range(N)]
    for A in Ps+[P]:
        for i in range(N):
            check(sum(A[i]) == 1)
            for j in range(N):
                check(w[i]*A[i][j] == w[j]*A[j][i])
    f = [Q(rng.randrange(-4,5)) for _ in states]
    g = [Q(rng.randrange(-4,5)) for _ in states]
    f0 = f[:]; g0 = g[:]
    for A in Ps:
        u = apply(f,A)
        check(apply(u,A)==u)
        check(inner(f,u,w)==inner(u,u,w))
    for n in range(6):
        pf = apply(f,P)
        energy = inner(f,f,w)-inner(f,pf,w)
        budget = Q(0)
        for A in Ps:
            u = apply(f,A)
            d = [x-y for x,y in zip(f,u)]
            budget += inner(d,d,w)
        check(len(Ps)*energy == budget)
        check(energy >= 0)
        check((2*n+1)*energy <= inner(f0,f0,w))
        check(inner(pf,pf,w) <= inner(f,f,w))
        check(inner(f,g0,w) == inner(f0,g,w))
        twice=g0[:]
        for _ in range(2*n): twice=apply(twice,P)
        check(inner(f,g,w)==inner(f0,twice,w))
        f=pf; g=apply(g,P)
    # Full coverage gives only constant fixed vectors for this positive law.
    seen={0}
    for _ in range(N):
        seen |= {j for i in seen for j in range(N) if P[i][j]>0}
    check(len(seen)==N)

# Finite support growth and one-sided telescoping error accounting.
for d in range(2,100):
    for r in range(1,9):
        n=d//(4*r)
        check(2*n*r <= d//2)
        check(d-2*n*r >= d//2)
        for p in (Q(0),Q(1,4),Q(3,4),Q(1)):
            check((1-p)**n <= 1)
            check(1-p**(2*n+1) >= (2*n+1)*(1-p)*p**(2*n))

# Massive Gaussian, all-time parity-column updates, rational cosine values.
# gamma is the spatial nearest-neighbour adjacency symbol / column precision.
x,c,t=s.symbols('x c t', positive=True)
d=s.symbols('d',positive=True)
gamma=(2*d-c)/(2*d+x+t)
check(s.simplify((1-(1+gamma)/2)-(x+t+c)/(2*(2*d+x+t)))==0)
a,m,p,w=s.symbols('a m p w',positive=True)
expr=(a*a*m*m+a*a*w*w+a*a*p*p)/(2*(6+a*a*m*m+a*a*w*w))
check(s.simplify(s.limit(expr/a**2,a,0)-(m*m+p*p+w*w)/12)==0)
for dim in (1,2,3):
    for k in range(1,33):
        aa=Q(1,k); mass=Q(3,2); mass2=(aa*mass)**2
        g=Q(2*dim)/(2*dim+mass2)
        gap=(1-g)/2
        check(gap==mass2/(2*(2*dim+mass2)))
        check(0<gap<=mass2/(4*dim))
        M=s.Matrix([[Q(1,2),g/2],[g/2,Q(1,2)]])
        check(M*s.Matrix([1,1])==(1-gap)*s.Matrix([1,1]))
        check(M*s.Matrix([1,-1])==gap*s.Matrix([1,-1]))

print(f'{checks} exact rational/symbolic assertions PASS')
