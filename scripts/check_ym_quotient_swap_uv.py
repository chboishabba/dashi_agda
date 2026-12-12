from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

checks = 0
# Literal base-cube face: tangential plaquettes on adjacent normal slices
# are wholly in the two different fragment coordinate sets.
for n in (4, 7, 11):
    for j,k,l in product(range(1,n-1), repeat=3):
        for t in (n-1,n):
            bases=((t,j,k,l),(t,j+1,k,l),(t,j,k+1,l))
            assert all(all(0<=z<n for z in x)==(t==n-1) for x in bases)
            checks+=1
# Wick formula for centered quadratic-pair product, on a rational
# positive Gaussian covariance fixture (AR(1), not Wilson).
r=F(1,2)
@lru_cache(None)
def wick(v):
    if not v: return F(1)
    if len(v)%2: return F(0)
    return sum(r**abs(v[0]-v[j])*wick(v[1:j]+v[j+1:]) for j in range(1,len(v)))
def terms(i):
    return ((F(1,4),(i,i,i+1,i+1)),(F(-1,4),(i,i)),(F(-1,4),(i+1,i+1)),(F(1,4),()))
def mean(ts): return sum(c*wick(v) for c,v in ts)
for i in range(20):
    assert mean(terms(i))==r*r/2; checks+=1
    for j in range(20):
        cov=sum(a*b*wick(tuple(sorted(v+w))) for a,v in terms(i) for b,w in terms(j))-mean(terms(i))*mean(terms(j))
        # Every connected Wick term has at least two cross pairings.
        assert abs(cov)<=16*sum(r**(2*abs(a-b)) for a in (i,i+1) for b in (j,j+1)); checks+=1
# Product Bernoulli compatibility test: distinguish original versus swapped
# distributions with a sample-average threshold and bound overlap by errors.
for n in (4,8,16,32,64):
    p,q=F(3,4),F(1,2)
    P=[comb(n,k)*p**k*(1-p)**(n-k) for k in range(n+1)]
    Q=[comb(n,k)*q**k*(1-q)**(n-k) for k in range(n+1)]
    A=[k for k in range(n+1) if F(k,n)>=(p+q)/2]
    errors=sum(P[k] for k in range(n+1) if k not in A)+sum(Q[k] for k in A)
    overlap=sum(min(a,b) for a,b in zip(P,Q))
    assert sum(P)==sum(Q)==1; checks+=1
    assert overlap<=errors; checks+=1
    assert errors<=4*(p*(1-p)+q*(1-q))/(n*(p-q)**2); checks+=1
    # Symmetric harmonic-mean weighting is bounded by overlap.
    assert sum(a*b/(a+b) for a,b in zip(P,Q))<=overlap; checks+=1
print(f'PASS {checks} exact rational/integer controls')
