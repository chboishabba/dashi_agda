from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
from random import Random

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Actual 3D dyadic link labels, trees, selected crossings and translated paths.
for n in (4, 6, 8):
    m = n // 2
    blocks = list(product(range(m), repeat=3))
    locals_ = list(product(range(2), repeat=3))
    links = {(x, d) for x in product(range(n), repeat=3) for d in range(3)}
    tree, selected, relative = set(), set(), set()
    incidence = {e: 0 for e in links}
    def vertex(b, y):
        return tuple(2*b[i]+y[i] for i in range(3))
    def step(x, d):
        return tuple((x[i]+(i==d)) % n for i in range(3))
    def block(x):
        return tuple(t//2 for t in x)
    for b in blocks:
        block_links = {(vertex(b,y), d) for y in locals_ for d in range(3)}
        tr = set()
        for y in locals_[1:]:
            d = max(i for i in range(3) if y[i])
            parent = tuple(y[i]-(i==d) for i in range(3))
            tr.add((vertex(b,parent), d))
        sel = {(vertex(b,tuple(int(i==d) for i in range(3))),d) for d in range(3)}
        rel = block_links-tr-sel
        check(len(block_links)==24 and len(tr)==7 and len(sel)==3 and len(rel)==14)
        check(not (tr & sel) and not (tr & rel) and not (sel & rel))
        tree |= tr
        selected |= sel
        relative |= rel
        for d in range(3):
            target = tuple((b[i]+(i==d))%m for i in range(3))
            for y in locals_:
                x = vertex(b,y)
                path = [(x,d), (step(x,d),d)]
                crosses = [e for e in path if block(e[0]) != block(step(*e))]
                check(len(crosses)==1)
                check(block(crosses[0][0])==b and block(step(*crosses[0]))==target)
                check(block(step(*path[-1]))==target)
                for e in path:
                    incidence[e] += 1
    check(tree | selected | relative == links)
    check(len(tree)==7*m**3 and len(selected)==3*m**3 and len(relative)==14*m**3)
    check(all(v==2 for v in incidence.values()))

# Exact Gaussian moments and connected cumulants. Conditional means can be
# arbitrary constants; an inserted deterministic Hessian has no mixed cumulant.
def partitions(labels):
    if not labels:
        yield []
        return
    i, rest = labels[0], labels[1:]
    for p in partitions(rest):
        yield [(i,)]+p
        for j in range(len(p)):
            yield p[:j]+[(i,)+p[j]]+p[j+1:]

def factorial(n):
    return prod(range(1,n+1))

def normal_moment(n):
    return 0 if n%2 else prod(range(1,n,2))

def moment(linears):
    coeff = [F(1)]
    for a,b in linears:
        q = [F(0)]*(len(coeff)+1)
        for j,c in enumerate(coeff):
            q[j] += b*c
            q[j+1] += a*c
        coeff = q
    return sum(c*normal_moment(j) for j,c in enumerate(coeff))

def cumulant(linears):
    n=len(linears)
    moments={}
    for k in range(1,n+1):
        for s in combinations(range(n),k):
            moments[s]=moment([linears[i] for i in s])
    return sum((-1)**(len(p)-1)*factorial(len(p)-1)*prod(moments[tuple(sorted(s))] for s in p)
               for p in partitions(tuple(range(n))))

rng=Random(369)
for n in range(2,8):
    for trial in range(8):
        lin=[(F(rng.randrange(-5,6),3), F(rng.randrange(-5,6),7)) for _ in range(n)]
        check(cumulant(lin)==(lin[0][0]*lin[1][0] if n==2 else 0))
        for j in range(n):
            modified=lin[:]
            modified[j]=(F(0),lin[j][1])
            check(cumulant(modified)==0)
# A non-Gaussian negative control: the centered fourth moment of a symmetric
# +/-1 score is 1, not 3; its fourth cumulant is -2, not zero.
check(F(1)-3*F(1)**2==-2)
print(f'{checks} exact assertions PASS (spatial source incidence and Gaussian cumulant algebra)')
