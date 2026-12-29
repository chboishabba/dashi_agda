from fractions import Fraction as F
from itertools import product
from math import factorial

checks=0
# Gamma(8,1) Laplace moments in the x=exp(-E) coordinate.
# Integration by parts of y^7 exp(-(n+1)y) gives 7!/(n+1)^8.
def moment(n): return F(1,(n+1)**8)
for n in range(65):
    for k in range(1,9):
        assert F(factorial(k-1),(n+1)**k) == (F(1,n+1) if k==1 else F(k-1,n+1)*F(factorial(k-2),(n+1)**(k-1)))
        checks+=1
    assert moment(n)>=moment(n+1)>0; checks+=1
# Rational lower bound for positive compact band mass from x(1-x).
eta=F(1,2048)
d=moment(1)-moment(2)
assert d>2*eta; checks+=1
assert 4*(d-eta)>0; checks+=1
# Exact rational bounds for exp(-x), using reciprocal of positive Taylor series.
def expneg_bounds(x,n=100):
    x=F(x); term=F(1); s=term
    for k in range(1,n+1):
        term*=x/k; s+=term
    first=term*x/(n+1)
    tail=first/(1-x/(n+2))
    return 1/(s+tail),1/s

def survival_bounds(x):
    lo,hi=expneg_bounds(x)
    p=sum(F(x)**k/factorial(k) for k in range(8))
    return p*lo,p*hi
lo4,hi4=survival_bounds(4); lo12,hi12=survival_bounds(12)
assert lo4-hi12>F(4,5); checks+=1
assert hi4-lo12<F(9,10); checks+=1
# Actual reflection half conditional Gram on a finite positive periodic
# transfer fixture. Extra retained coordinates increase squared norm, not decrease.
P=((F(3,4),F(1,4)),(F(1,4),F(3,4)))
for L in (6,8,10):
    h=L//2
    states=list(product((0,1),repeat=L))
    w={}
    for x in states:
        p=F(1)
        for j in range(L): p*=P[x[j]][x[(j+1)%L]]
        w[x]=p
    Z=sum(w.values())
    def E(fn): return sum(w[x]*fn(x) for x in states)/Z
    def conditional(fn,keep):
        den={}; num={}
        for x in states:
            key=tuple(x[i] for i in keep)
            den[key]=den.get(key,F(0))+w[x]
            num[key]=num.get(key,F(0))+w[x]*fn(x)
        return lambda x:num[tuple(x[i] for i in keep)]/den[tuple(x[i] for i in keep)]
    for u in range(1,h):
        for v in range(u+1,h):
            f=lambda x: F(x[u]-x[v])
            reflected=lambda x: F(x[-u]-x[-v])
            m=conditional(f,(0,h)); mr=conditional(reflected,(0,h))
            assert all(m(x)==mr(x) for x in states); checks+=len(states)
            norm=E(lambda x:m(x)**2)
            assert norm==E(lambda x:f(x)*reflected(x)); checks+=1
            def C(j): return E(lambda x:F(x[0]*x[j%L]))
            assert norm==C(2*u)-2*C(u+v)+C(2*v); checks+=1
            assert norm>0; checks+=1
            extra=conditional(f,(0,h,u))
            assert E(lambda x:extra(x)**2)>=norm; checks+=1
            assert E(lambda x:extra(x)*reflected(x))==norm; checks+=1
print(f'PASS {checks} exact rational controls')
