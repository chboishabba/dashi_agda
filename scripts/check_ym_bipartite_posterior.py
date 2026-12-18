from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import hashlib
from pathlib import Path

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

# All edge subsets up to size five in two nonaliased cubical box graphs.
for shape in [(3,3),(2,2,2),(3,2,2)]:
    vs=list(product(*(range(l) for l in shape)))
    E=[(x,y) for x in vs for y in vs if x<y and sum(abs(a-b) for a,b in zip(x,y))==1]
    for k in range(1,6):
        for es in combinations(E,k):
            deg={v:sum(v in e for e in es) for v in set(sum((list(e) for e in es),[]))}
            if min(deg.values())<2:continue
            check(k==4)
            check(len(deg)==4 and set(deg.values())=={2})
            check(len([j for j in range(len(shape)) if len({v[j] for v in deg})>1])==2)
    for x,y in E:check(sum(x)%2!=sum(y)%2)

# Uniform single-face square-exponential envelope, dyadic analogue.
# 2^(X^2/beta)-1 <= (C/beta) 2^(3X) on the exact integer subgrid.
for r in range(1,17):
    beta=r*r
    for x in range(0,2*beta+1,r):
        check(beta*(2**(x*x//beta)-1)<=4*2**(3*x))

# Correlated all-set law; subset expansion uses joint moments, not independence.
for n in range(2,6):
    states=list(product((0,2,4),repeat=n))
    for tilt in (1,2,5):
        weights=[F(tilt if len(set(x))==1 else 1) for x in states]
        weights=[w/sum(weights) for w in weights]
        def avg(vals):return sum(w*v for w,v in zip(weights,vals))
        beta=4
        sets=[s for k in range(n+1) for s in combinations(range(n),k)]
        C=max([F(1)]+[avg([2**(3*sum(x[j] for j in s)) for x in states]) for s in sets])
        # C is deliberately crude: C^|s| bounds every nonempty joint moment.
        for s in sets:
            vals=[2**(sum(x[j]**2 for j in s)//beta) for x in states]
            exact=avg(vals)
            expanded=sum(avg([__import__('functools').reduce(lambda a,j:a*(2**(x[j]**2//beta)-1), t,F(1)) for x in states]) for k in range(len(s)+1) for t in combinations(s,k))
            check(exact==expanded)
            check(exact<=(1+4*C/beta)**len(s))

# SU(2) heat eigenvalues: a pure square has a single common representation.
# In powers of z^(1/3), fundamental total degree 12, next total degree 32.
for l in range(1,25):
    degree=4*l*(l+2)
    check(degree==12 if l==1 else degree>=32)

# Exact scales using n=R^k, q=R, z^8=q/n.
# n*z^12=(q^3/n)^(1/2) -> 0 for k>3.
for k in range(4,10):
    for R in range(2,30):
        n=R**k;q=R
        check(F(q**3,n)==F(1,R**(k-3)))
        check(F(q**3,n)<1)
# Rational exponents for old/new pressure cutoff, epsilon ~ beta^-1/7 B^9/7.
check(F(9,7)-2==F(-5,7))
check(F(9,7)+2-4==F(-5,7))
check(F(2,1)+F(1,7)==F(15,7))
print(f'{checks} exact assertions PASS')
