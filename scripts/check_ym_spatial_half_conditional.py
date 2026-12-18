from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from random import Random

checks=0
# Exact anisotropic two-dimensional periodic nearest-neighbor scalar fixture.
# Reflection in spatial coordinate; time-boundary representative on two time slices.
# This is a diagnostic of conditional projection, not a Wilson group calculation.
for L,T in ((4,3),(4,4)):
    N=L*T
    states=list(product((-1,1),repeat=N))
    def idx(x,t): return (x%L)*T+(t%T)
    weights=[2**sum(s[idx(x,t)]==s[idx(x+1,t)] for x in range(L) for t in range(T)) * 3**sum(s[idx(x,t)]==s[idx(x,t+1)] for x in range(L) for t in range(T)) for s in states]
    Z=sum(weights)
    def ip(a,b): return sum(w*x*y for w,x,y in zip(weights,a,b))/Z
    def Q(v,keep):
        den=defaultdict(int); num=defaultdict(F); keys=[]
        for s,w,y in zip(states,weights,v):
            k=tuple(s[i] for i in keep); keys.append(k); den[k]+=w; num[k]+=w*y
        return [num[k]/den[k] for k in keys]
    cut=tuple(idx(x,t) for x in (0,2) for t in range(T))
    exterior=tuple(idx(x,t) for x in (0,2,3) for t in range(T))
    A=tuple(idx(x,t) for x in range(L) for t in (0,T//2))
    E=tuple(sorted(set(A)&set(exterior)))
    # Center-free temporal differences at x=1.
    u=[F(s[idx(1,0)]-s[idx(1,1)]) for s in states]
    z=[F(s[idx(1,1)]-s[idx(1,2)]) for s in states]
    ru=[F(s[idx(3,0)]-s[idx(3,1)]) for s in states]
    rz=[F(s[idx(3,1)]-s[idx(3,2)]) for s in states]
    for v,rv in ((u,ru),(z,rz),([a-2*b for a,b in zip(u,z)],[a-2*b for a,b in zip(ru,rz)])):
        m=Q(v,A); e=Q(m,E); p=Q(v,cut)
        assert e==Q(v,E); checks+=1
        assert p==Q(v,exterior); checks+=1
        assert ip(p,p)==ip(v,rv); checks+=1
        assert ip(e,e)<=ip(p,p); checks+=1
        diff=[a-b for a,b in zip(m,e)]
        assert ip(diff,diff)==ip(m,m)-ip(e,e); checks+=1
        assert ip(diff,diff)>=ip(m,m)-ip(v,rv); checks+=1
# Halfspace reflected kernel Schur tail on finite grid, exact rational.
for D in range(1,9):
    pts=list(product(range(D,D+3),range(-1,2),range(-1,2)))
    for x in pts:
        row=sum(F(1,(1+max(x[0]+y[0],abs(x[1]-y[1]),abs(x[2]-y[2])))**8) for y in pts)
        assert row<=F(26,5*(2*D-1)**5); checks+=1
# Joint exterior countercontrol: both separate margins exactly zero, joint almost perfect.
for r in (F(1,2),F(9,10),F(99,100),F(999,1000)):
    ss=list(product((-1,1),repeat=3))
    def ev(fn): return sum(F(1,8)*(1+r*a*b*c)*fn(a,b,c) for a,b,c in ss)
    for sign in (-1,1):
        assert ev(lambda a,b,c:a*(b==sign))==0; checks+=1
        assert ev(lambda a,b,c:a*(c==sign))==0; checks+=1
        for s in (-1,1):
            assert ev(lambda a,b,c:(a-r*b*c)*(b==sign)*(c==s))==0; checks+=1
    assert ev(lambda a,b,c:(r*b*c)**2)==r*r; checks+=1
    assert ev(lambda a,b,c:(a-r*b*c)**2)==1-r*r; checks+=1
print(f'PASS {checks} exact rational/integer controls')
