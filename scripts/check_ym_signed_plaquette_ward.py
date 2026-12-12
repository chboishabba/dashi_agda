"""Exact finite checks: original opposite-edge incidence and signed source algebra."""
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
from random import Random
checks=0
def check(x):
    global checks
    assert x
    checks+=1
def shift(x,i,L):
    y=list(x);y[i]=(y[i]+1)%L[i];return tuple(y)
for L in [(3,3,3),(3,4,5),(4,4,4),(3,3,3,3),(4,3,4,3),(5,5,5,5)]:
    d=len(L); incidence=defaultdict(set); faces={}
    for x in product(*(range(n) for n in L)):
        for i in range(d):
            for j in range(i+1,d):
                p=x,i,j; E={(x,i),(shift(x,j,L),i),(x,j),(shift(x,i,L),j)};faces[p]=E
                for e in E:incidence[e].add(p)
    for (x,i,j),E in faces.items():
        for a,b,t in [(i,j,(x,j)),(j,i,(x,i))]:
            u=(x,a);v=(shift(x,b,L),a)
            check(incidence[u]&incidence[v]=={(x,i,j)})
            check(t in E and t not in (u,v))
# Actual quaternion mixed derivative: word U^-1 T V R^-1.
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return(a[0],-a[1],-a[2],-a[3])
def neg(a):return tuple(-x for x in a)
I=(Q(1),Q(0),Q(0),Q(0));basis=[(Q(0),Q(1),Q(0),Q(0)),(Q(0),Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(0),Q(1))]
def prod(*xs):
    y=I
    for x in xs:y=mul(y,x)
    return y
G=[I,neg(I),*basis,(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),)*4];rng=Random(49)
for _ in range(1200):
    u,t,v,r=[rng.choice(G) for _ in range(4)];w=prod(inv(u),t,v,inv(r));mixed=0
    for a in basis:
        b=prod(inv(t),a,t);z=prod(inv(u),neg(a),t,b,v,inv(r));mixed-=z[0]
        check(-z[0]==prod(inv(u),mul(a,a),t,v,inv(r))[0])
    check(mixed==-3*w[0])
# Exact finite analogue of mixed integration by parts with correlated joint law.
# The signed density second difference has zero marginals; no factorization.
for w in product(range(1,5),repeat=4):
    z=sum(w);mu=[Q(x,z) for x in w];sig=[1,-1,-1,1];h=[Q(s)/p for s,p in zip(sig,mu)]
    check(sum(mu[k]*h[k] for k in (0,1))==0);check(sum(mu[k]*h[k] for k in (2,3))==0)
    check(sum(mu[k]*h[k] for k in (0,2))==0);check(sum(mu[k]*h[k] for k in (1,3))==0)
    for a,b,c in [(2,3,-5),(-3,2,4)]:
        f=[a*x+b*y+c*x*y for x,y in product((0,1),repeat=2)]
        check(sum(p*t*v for p,t,v in zip(mu,h,f))==c)
# Weighted all-set exponential Jensen comparator: product Bernoulli expansion.
for u in product([Q(0),Q(1,3),Q(2,3),Q(1)],repeat=3):
    for z in product(range(1,4),repeat=3):
        s=Q(0)
        for mask in product((0,1),repeat=3):
            prob=Q(1);val=Q(1)
            for k,m in enumerate(mask):prob*=u[k] if m else 1-u[k];val*=z[k] if m else 1
            s+=prob*val
        a=Q(1)
        for k in range(3):a*=1+u[k]*(z[k]-1)
        check(s==a)
# Conditional covariance splitting for signed coefficients, arbitrary correlated latent law.
for _ in range(500):
    w=[rng.randrange(1,8) for i in range(8)];z=sum(w);a,b=[rng.randrange(-4,5) for i in range(2)]
    f=[a*(i%2)+b*((i//2)%2) for i in range(8)];mean=Q(sum(x*y for x,y in zip(w,f)),z)
    var=sum(Q(x,z)*(y-mean)**2 for x,y in zip(w,f));contact=0;latent=0
    for k in (0,4):
        mass=sum(w[k:k+4]);m=Q(sum(w[i]*f[i] for i in range(k,k+4)),mass)
        contact+=sum(Q(w[i],z)*(f[i]-m)**2 for i in range(k,k+4));latent+=Q(mass,z)*(m-mean)**2
    check(var==contact+latent);check(contact>=0 and latent>=0)
print(f'{checks} exact assertions PASS')
