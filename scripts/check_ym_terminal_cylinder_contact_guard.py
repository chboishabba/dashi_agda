from fractions import Fraction as Q
from itertools import product
from random import Random
r = Random(410)
n = 0
for m in (2,3,4):
    L = 12
    for _ in range(6000):
        b = [r.randrange(L) for i in range(4)]
        c = [r.randrange(L) for i in range(4)]
        u = [r.randrange(2*m-1) for i in range(4)]
        v = [r.randrange(2*m-1) for i in range(4)]
        def d(a,b,l):
            return sum(min((x-y)%l,(y-x)%l) for x,y in zip(a,b))
        x = [m*a+k for a,k in zip(b,u)]
        y = [m*a+k for a,k in zip(c,v)]
        assert d(x,y,m*L) >= m*d(b,c,L)-8*(m-1)
        n += 1
for _ in range(500):
    # F and G have identical marginals by exchange symmetry; S retains G.
    weights = {(i,j):r.randrange(1,20) for i,j in product(range(3),repeat=2) if i<=j}
    w = {(i,j):weights[min(i,j),max(i,j)] for i,j in product(range(3),repeat=2)}
    z = sum(w.values())
    ef = sum(Q(p*i,z) for (i,j),p in w.items())
    eg = sum(Q(p*j,z) for (i,j),p in w.items())
    cov = sum(Q(p*i*j,z) for (i,j),p in w.items())-ef*eg
    var = sum(Q(p*i*i,z) for (i,j),p in w.items())-ef**2
    cv = sum(Q(sum(w[i,j] for i in range(3)),z)*(sum(Q(w[i,j]*i*i,sum(w[k,j] for k in range(3))) for i in range(3))-sum(Q(w[i,j]*i,sum(w[k,j] for k in range(3))) for i in range(3))**2) for j in range(3))
    assert var-cov == sum(Q(p*(i-j)**2,2*z) for (i,j),p in w.items()) >= cv/2
    n += 1
print(n, 'exact controls PASS')
