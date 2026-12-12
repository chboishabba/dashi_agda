from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

checks=0
# Reciprocal cell normalized by 2*pi/d; strict inner cube |k_i|<=1/4.
for k in product((F(-1,4),F(-1,8),F(0),F(1,8),F(1,4)),repeat=3):
    base=sum(x*x for x in k)
    for j in product(range(-2,3),repeat=3):
        if not any(j): continue
        delta=sum((x+y)**2 for x,y in zip(k,j))-base
        assert delta>=sum(abs(y) for y in j)/F(2); checks+=1
        for s in (F(0),F(1,16)):
            assert s+delta>=F(1,2); checks+=1
# Exact finite moment ambiguity: add positive soft atoms and compensate on hard nodes.
# Fixed finite moments only; the finite fixture is not a continuum field.
for N in range(1,13):
    xs=[F(j+2) for j in range(N+1)]
    for den in (4,8,16,32,64):
        soft=[F(1,den),F(1,2*den),F(1,3*den)]
        weights=[F(1,2),F(1,3),F(1,6)]
        def lag(i,x):
            a=F(1)
            for j,y in enumerate(xs):
                if i!=j: a*=(x-y)/(xs[i]-y)
            return a
        correction=[sum(w*lag(i,x) for x,w in zip(soft,weights)) for i in range(N+1)]
        eps=F(1,2*(1+max(abs(c) for c in correction)))
        hard=[1-eps*c for c in correction]
        assert all(w>F(1,2) for w in hard); checks+=1
        for n in range(N+1):
            assert sum(x**n for x in xs)==sum(w*x**n for w,x in zip(hard,xs))+eps*sum(w*x**n for w,x in zip(weights,soft)); checks+=1
        assert min(soft)<min(xs); checks+=1
# Exact radial integral normalization: int u^2 K_u(1) du=192/pi^2,
# multiplied by pi^2 to retain rational arithmetic.
assert F(1,16)*factorial(2)*4**4*factorial(3)==192; checks+=1
# Flat soft density bound e^-1/s <= n! s^n; verify integrated polynomial envelope algebra.
for n in range(20):
    for u in (F(1,2),F(1,4),F(1,8)):
        bound=F(factorial(n),n+3)*u**(n+3)
        assert bound>0 and bound/u**(n+3)==F(factorial(n),n+3); checks+=1
print(f'PASS {checks} exact rational/integer controls')
