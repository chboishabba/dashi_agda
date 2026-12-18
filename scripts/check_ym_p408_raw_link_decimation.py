"""Exact finite checks for P.408 raw-link decimation; not continuum evidence."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import factorial, prod

count = 0

def check(test):
    global count
    assert test
    count += 1


def multi(n, d):
    if d == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in multi(n-i, d-1):
                yield (i,) + tail


def haar_moment(k):
    if any(i % 2 for i in k):
        return Q(0)
    return Q(prod(prod(range(1, i, 2)) for i in k),
             prod(range(4, 4+sum(k), 2)))

# Compare the original S^3 coordinate moment expansion with the radial
# partition expansion sum_n (b.b/4)^n/(n!(n+1)!).
for degree in range(13):
    for k in multi(degree, 4):
        a = haar_moment(k) / prod(factorial(i) for i in k)
        if any(i % 2 for i in k):
            b = Q(0)
        else:
            n = degree//2
            b = Q(1, 4**n * factorial(n+1) * prod(factorial(i//2) for i in k))
        check(a == b)
for i in range(4):
    for j in range(4):
        k = tuple(int(i == a)+int(j == a) for a in range(4))
        check(haar_moment(k) == Q(int(i == j), 4))

# Literal periodic original plaquette inventory; each mu-face has exactly
# one selected mu-link. Other faces have none.
for L in [(4,4,4,4), (6,4,6,4), (6,6,6,6)]:
    sites = list(product(*(range(l) for l in L)))
    def step(x, i, s=1):
        return tuple((v+s) % L[j] if i == j else v for j,v in enumerate(x))
    for mu in range(4):
        def selected(x, i):
            return i == mu and sum(x[j] for j in range(4) if j != mu)%2 == 0
        for x in sites:
            for i,j in combinations(range(4),2):
                edges = [(x,i),(step(x,i),j),(step(x,j),i),(x,j)]
                check(sum(selected(y,d) for y,d in edges) == int(mu in (i,j)))
        if min(L) >= 6:
            x = (0,0,0,0)
            for nu in range(4):
                if nu == mu:
                    continue
                def centers(y):
                    return {step(y,i,s) for i in range(4) if i!=mu for s in (-1,1)}
                yp,ym = step(x,nu),step(x,nu,-1)
                check(centers(yp)&centers(ym) == {x})
                check(not selected(yp,mu) and not selected(ym,mu))

# Actual cancellation staples: choose +/- identity, 3 each; two opposite
# neighbors have equal or opposite signs. At b=0 mixed effective-action
# curvature is -beta^2 sigma_1 sigma_2/4 for the shared generator.
seen=set()
for sig in product((-1,1), repeat=6):
    if sum(sig):
        continue
    for beta in (Q(1), Q(5,3), Q(9)):
        cross = -beta*beta*sig[0]*sig[1]*haar_moment((0,2,0,0))
        check(cross == -beta*beta*sig[0]*sig[1]/4)
        seen.add((cross>0)-(cross<0))
check(seen == {-1,1})

# Exact normalized total covariance identity on nonuniform outer fibres.
for p,q in product(range(1,5),repeat=2):
    for a,b,c,d in product(range(-2,3),repeat=4):
        # conditional joint marks are (a,c),(b,d) on fibre 0 and
        # (b,c),(a,d) on fibre 1, with opposite weights.
        w = [Q(p),Q(q),Q(2*q),Q(2*p)]
        f = [a,b,b,a]; g = [c,d,c,d]
        z=sum(w); z0=sum(w[:2]); z1=sum(w[2:])
        F=[sum(w[i]*f[i] for i in J)/zz for J,zz in [(range(2),z0),(range(2,4),z1)]]
        G=[sum(w[i]*g[i] for i in J)/zz for J,zz in [(range(2),z0),(range(2,4),z1)]]
        H=[sum(w[i]*f[i]*g[i] for i in J)/zz for J,zz in [(range(2),z0),(range(2,4),z1)]]
        cov=sum(w[i]*f[i]*g[i] for i in range(4))/z-sum(w[i]*f[i] for i in range(4))*sum(w[i]*g[i] for i in range(4))/z**2
        check(cov == (z0*(H[0]-F[0]*G[0])+z1*(H[1]-F[1]*G[1]))/z + z0*z1*(F[0]-F[1])*(G[0]-G[1])/z**2)
print(f'{count} exact assertions PASS')
