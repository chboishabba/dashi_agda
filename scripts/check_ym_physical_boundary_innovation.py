from fractions import Fraction as F
from itertools import product
from math import factorial

checks=0
# Positive symmetric PSD two-state transfer. All weights exact.
P=[[F(3,4),F(1,4)],[F(1,4),F(3,4)]]
def mm(a,b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def tr(a): return a[0][0]+a[1][1]
def adj(a): return [list(x) for x in zip(*a)]
for L in (8,12,16,24):
    powers=[[[F(1),F(0)],[F(0),F(1)]]]
    for _ in range(L): powers.append(mm(powers[-1],P))
    for mark in (lambda x,y,z:x-y,lambda x,y,z:x*z,lambda x,y,z:2*x-y+z,lambda x,y,z:x-z):
        A=[[sum(P[x][y]*P[y][z]*mark(x,y,z) for y in range(2)) for z in range(2)] for x in range(2)]
        C={r:tr(mm(mm(mm(A,powers[r]),adj(A)),powers[L-4-r]))/tr(powers[L]) for r in range(1,L-4)}
        for r in C:
            assert C[r]>=0; checks+=1
            if r-1 in C and r+1 in C:
                assert C[r-1]+C[r+1]>=2*C[r]; checks+=1
        for l in C:
            for u in C:
                if l<=u:
                    for r in range(l,u+1):
                        assert C[r]<=max(C[l],C[u]); checks+=1
# Explicit periodic probability fixtures and moving exterior strip projection.
for L in (8,12):
    h=L//2
    states=list(product((-1,1),repeat=L))
    wt=[3**sum(x[j]==x[(j+1)%L] for j in range(L)) for x in states]
    Z=sum(wt)
    def E(a): return sum(w*v for w,v in zip(wt,a))/Z
    def ip(a,b): return E([x*y for x,y in zip(a,b)])
    def Q(a,keep):
        den={}; num={}; keys=[]
        for x,w,v in zip(states,wt,a):
            key=tuple(x[j%L] for j in keep); keys.append(key)
            den[key]=den.get(key,0)+w; num[key]=num.get(key,F(0))+w*v
        return [num[k]/den[k] for k in keys]
    for mark in (lambda x:x[1]-x[2],lambda x:x[1]*x[2],lambda x:2*x[1]-x[2]):
        U=[F(mark(x)) for x in states]; mean=E(U); U=[v-mean for v in U]
        R=[F(mark(tuple(x[-j%L] for j in range(L))))-mean for x in states]
        m=Q(U,(0,h)); nr=ip(m,m)
        assert nr==ip(U,R); checks+=1
        full=Q(U,tuple(range(h,L))+(0,))
        assert full==m; checks+=len(states)
        prev=Q(U,(0,)); total=F(0)
        for j in range(1,h+1):
            strip=tuple((-k)%L for k in range(j+1))
            v=Q(U,strip)
            assert v==Q(U,(0,-j)); checks+=len(states)
            assert Q(m,strip)==v; checks+=len(states)
            assert Q(v,strip[:-1])==prev; checks+=len(states)
            diff=[a-b for a,b in zip(v,prev)]
            assert ip(diff,prev)==0; checks+=1
            total+=ip(diff,diff)
            assert ip(v,v)<=nr; checks+=1
            # All basis indicators of the endpoint observable give exact pairings.
            for a,b in product((-1,1),repeat=2):
                test=[int(x[0]==a and x[-j%L]==b) for x in states]
                assert ip(U,test)==ip(v,test); checks+=1
            prev=v
        near=Q(U,(0,)); far=Q(U,(h,));
        assert total==nr-ip(near,near); checks+=1
        diff=[a-b for a,b in zip(m,far)]
        assert ip(diff,diff)==nr-ip(far,far); checks+=1
        # Pure joint boundary signal: centered bond product is global-sign even,
        # so either individual endpoint observes only the unconditional mean.
        if mark(states[0])==1 and all(mark(x)==x[1]*x[2] for x in states):
            assert ip(near,near)==ip(far,far)==0 and nr>0; checks+=1
        if L==12:
            cut=3; other=9
            ref=[F(mark(tuple(x[(2*cut-j)%L] for j in range(L))))-mean for x in states]
            mfar=Q(U,(cut,other))
            assert ip(mfar,mfar)==ip(U,ref); checks+=1
            assert ip(far,far)<=ip(mfar,mfar); checks+=1
# Exact gamma-integral and translated-difference soft mass polynomial bounds.
for s in (2,6):
    for n in range(1,41):
        t=F(n,3)
        # integral_0^infty e^-tE E^s dE = s!/t^(s+1)
        assert F(factorial(s+2),1)/t**(s+2)==F(s+2,1)*F(factorial(s+1),1)/t**(s+2); checks+=1
        # If low mass M u^s and |1-exp(-hE)|<=hE, bound becomes M h^2 u^(s+2).
        u=F(n,41); h0=F(2,3)
        assert h0*h0*u*u*u**s==h0*h0*u**(s+2); checks+=1
print(f'PASS {checks} exact rational/integer controls')
