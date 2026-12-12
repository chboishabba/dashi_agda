"""Exact finite reversible soft-packet controls; not a Wilson or L5 proof."""
from fractions import Fraction as F
from random import Random
from itertools import product

rng = Random(51)
X = list(product((-1, 1), repeat=3))
N = len(X)

def avg(xs):
    return sum(xs, F(0))/N

def dot(x,y):
    return avg([a*b for a,b in zip(x,y)])

def char(x, mask):
    return x[0]**(mask&1)*x[1]**((mask>>1)&1)*x[2]**((mask>>2)&1)

cases = 0
for _ in range(96):
    eig = [F(rng.randint(5,19),20) for i in range(3)]
    n = rng.randint(1,5)
    K = [[F(1,8)*prod for y in X for prod in [
        (1+eig[0]**n*x[0]*y[0])*(1+eig[1]**n*x[1]*y[1])*(1+eig[2]**n*x[2]*y[2])]] for x in X]
    modes = rng.sample(range(1,8),3)
    c = [F(rng.choice([-3,-2,-1,1,2,3])) for m in modes]
    rates = [(eig[0]**(m&1)*eig[1]**((m>>1)&1)*eig[2]**((m>>2)&1))**n for m in modes]
    f = [sum(a*char(x,m) for a,m in zip(c,modes)) for x in X]
    v = [sum(a*char(x,m)/r for a,m,r in zip(c,modes,rates)) for x in X]
    Pn = lambda a: [sum(k*b for k,b in zip(row,a)) for row in K]
    assert Pn(v)==f
    q = Pn([a*a for a in v])
    d = [a-b*b for a,b in zip(q,f)]
    assert min(d)>=0
    assert avg(d)==dot(v,v)-dot(f,f)
    assert avg(d)<=(min(rates)**-2-1)*dot(f,f)
    B = [F(rng.randint(-7,7)) for x in X]
    B = [a-avg(B) for a in B]
    # Actual two-ended joint distribution, conditional on the middle.
    response = sum(B[i]*K[i][j]*K[i][k]*v[j]*v[k]
                   for i,j,k in product(range(N),repeat=3))/N
    assert response==dot(B,[a*a for a in f])
    second = sum(K[i][j]*K[i][k]*(v[j]*v[k]-f[i]**2)**2
                 for i,j,k in product(range(N),repeat=3))/N
    assert second==avg([2*a*a*b+b*b for a,b in zip(f,d)])
    ordinary = dot(B,[a*a for a in Pn(f)])
    assert abs(response-ordinary)<=max(map(abs,B))*(min(rates)**-2-1)*dot(f,f)
    cases+=7
print(f'PASS {cases} exact rational assertions across 96 multi-mode packets; finite stationary comparator only')
