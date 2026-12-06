"""Exact cube incidence, conditional spectral-state and negative controls.
No continuous Wilson integral, physical gap, or kernel claim.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random

checks = 0

def check(condition):
    global checks
    assert condition
    checks += 1

# Free edges have both vertices inside the R^4 cube. Include one exterior
# layer to count every plaquette touching a free edge, including seams.
for R in range(2, 9):
    def inside(x):
        return all(0 <= t < R for t in x)
    def step(x, i):
        y = list(x); y[i] += 1; return tuple(y)
    vertices = list(product(range(R), repeat=4))
    edges = {(x, i) for x in vertices for i in range(4) if inside(step(x, i))}
    internal = temporal = boundary = 0
    for x in product(range(-1, R+1), repeat=4):
        for i, j in combinations(range(4), 2):
            flags = [(x,i) in edges, (step(x,i),j) in edges,
                     (step(x,j),i) in edges, (x,j) in edges]
            if all(flags):
                internal += 1
                temporal += int(i == 0)
            elif any(flags):
                boundary += 1
    # Increasing-coordinate rooted tree, one edge per nonroot vertex.
    tree = set()
    for x in vertices:
        if any(x):
            i = next(i for i in range(4) if x[i])
            y = list(x); y[i] -= 1
            tree.add((tuple(y), i))
    check(tree <= edges)
    check(len(tree) == R**4-1)
    check(len(edges) == 4*(R-1)*R**3)
    check(len(edges-tree) == 3*R**4-4*R**3+1)
    check(internal == 6*(R-1)**2*R**2)
    check(temporal == 3*(R-1)**2*R**2)
    check(boundary == 24*(R-1)*R**2)
    check(len(edges-tree)-temporal == 2*R**3-3*R**2+1)
    check(Q(boundary,internal) == Q(4,R-1))

# Original-style stationary three-time law with positive, reversible
# transfer P = q I +(1-q) 1 pi. The exterior contains X_-1 and X_+1.
# An arbitrary event or bounded energy depends on the full history.
rng = Random(20)
for weights in [(1,1,1),(1,2,7),(1,9,90)]:
    pi = [Q(w,sum(weights)) for w in weights]
    for q in [Q(1,4),Q(3,4),Q(99,100),Q(999,1000)]:
        P = [[q*int(i==j)+(1-q)*pi[j] for j in range(3)] for i in range(3)]
        paths = list(product(range(3), repeat=3))
        law = {(i,j,k):pi[i]*P[i][j]*P[j][k] for i,j,k in paths}
        ext = {(i,k):sum(law[i,j,k] for j in range(3)) for i,k in product(range(3),repeat=2)}
        for _ in range(30):
            f = [Q(rng.randint(-5,5)) for i in range(3)]
            mean = sum(p*v for p,v in zip(pi,f)); f = [v-mean for v in f]
            nrm = sum(p*v*v for p,v in zip(pi,f))
            if not nrm: continue
            g = {(i,k):sum(law[i,j,k]*f[j] for j in range(3))/ext[i,k] for i,k in ext}
            residual = sum(law[i,j,k]*(f[j]-g[i,k])**2 for i,j,k in paths)
            check(residual <= (1-q*q)*nrm)
            check(residual <= 2*(1-q)*nrm)
            for cap in [Q(1),Q(7),Q(1,2)]:
                energy = {t:cap*Q(rng.randrange(11),10) for t in paths}
                B = max(sum(law[i,j,k]*energy[i,j,k] for j in range(3))/ext[i,k] for i,k in ext)
                a = sum(law[t]*energy[t]*f[t[1]]**2 for t in paths)
                b = sum(law[t]*energy[t]*g[t[0],t[2]]**2 for t in paths)
                r = sum(law[t]*energy[t]*(f[t[1]]-g[t[0],t[2]])**2 for t in paths)
                check(b <= B*nrm)
                check(r <= cap*residual)
                check(a <= 2*B*nrm+2*cap*residual)
                # Squared triangle bound without floating square roots.
                check(a <= b+r or (a-b-r)**2 <= 4*b*r)
            for bad in [lambda t:t[1]==0, lambda t:t[0]!=t[2], lambda t:t[0]==t[1]==t[2]]:
                eps = max(sum(law[i,j,k]*int(bad((i,j,k))) for j in range(3))/ext[i,k] for i,k in ext)
                a = sum(law[t]*int(bad(t))*f[t[1]]**2 for t in paths)
                check(a <= (2*eps+2*(1-q*q))*nrm)
            check(sum(law[t]*(f[t[0]]-f[t[1]])**2 for t in paths)==2*(1-q)*nrm)

# Tiny equilibrium rare weight alone says nothing about a normalized low
# state: the centered indicator has relative bad mass 1-eps.
for k in range(2, 100):
    eps = Q(1, k*k)
    nrm = eps*(1-eps)**2+(1-eps)*eps**2
    check(eps*(1-eps)**2/nrm == 1-eps)
    check(1-eps >= Q(3,4))

# Multiple possibly overlapping bad regions in one time window.
# Condition on their common exterior once, not on each event separately.
for weights in [(1,3),(1,31)]:
    pi = [Q(w,sum(weights)) for w in weights]
    for q in [Q(1,4),Q(9,10),Q(999,1000)]:
        P = [[q*int(i==j)+(1-q)*pi[j] for j in range(2)] for i in range(2)]
        paths = list(product(range(2), repeat=5))
        law = {t:pi[t[0]]*P[t[0]][t[1]]*P[t[1]][t[2]]*P[t[2]][t[3]]*P[t[3]][t[4]] for t in paths}
        f = [1-pi[0],-pi[0]]
        nrm = sum(pi[i]*f[i]**2 for i in range(2))
        for regions in [[(1,2),(2,3)],[(1,),(3,)],[(1,2,3),(2,)]]:
            exts = [tuple(i for i in range(5) if i not in r) for r in regions]
            common = tuple(i for i in range(5) if all(i not in r for r in regions))
            def conditional(values, coords):
                den, num = {}, {}
                for t in paths:
                    key = tuple(t[i] for i in coords)
                    den[key] = den.get(key,0)+law[t]
                    num[key] = num.get(key,0)+law[t]*values[t]
                return {k:num[k]/den[k] for k in den}
            bads = [{t:int(all(t[i]==0 for i in r)) for t in paths} for r in regions]
            eps = [max(conditional(b,e).values()) for b,e in zip(bads,exts)]
            union = {t:int(any(b[t] for b in bads)) for t in paths}
            union_cond = conditional(union,common)
            check(max(union_cond.values()) <= sum(eps))
            for bad,ep in zip(bads,eps):
                check(max(conditional(bad,common).values()) <= ep)
            actual = sum(law[t]*union[t]*f[t[2]]**2 for t in paths)
            check(actual <= (2*min(1,sum(eps))+2*(1-q**4))*nrm)
            # The error from the physical projection is incurred ONCE.
            g = conditional({t:f[t[2]] for t in paths},common)
            err = sum(law[t]*(f[t[2]]-g[tuple(t[i] for i in common)])**2 for t in paths)
            check(err <= (1-q**4)*nrm)

print(f'{checks} exact finite assertions PASS')
