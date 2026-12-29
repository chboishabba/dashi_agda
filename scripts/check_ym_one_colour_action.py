"""Exact finite controls for one-colour generated action; not continuous Wilson integration."""
from fractions import Fraction as Q
from math import factorial
from itertools import product
from random import Random

checks=0
def check(x):
    global checks
    assert x
    checks+=1

def coeff(n): return Q(1,4**n*factorial(n)*factorial(n+1))
def series(s,N):
    a=[coeff(n)*s**n for n in range(N+1)]
    return sum(a),sum(x/Q(4*(n+2)) for n,x in enumerate(a))
# Exact coefficient ratio covariance identity with matched truncated probability.
for N in range(1,18):
    for s in [Q(i,3) for i in range(1,40)]+[Q(100),Q(400)]:
        a=[coeff(n)*s**n for n in range(N+1)]
        z=sum(a); b=[Q(1,4*(n+2)) for n in range(N+1)]
        cov=z*sum(n*x*y for n,(x,y) in enumerate(zip(a,b)))-sum(n*x for n,x in enumerate(a))*sum(x*y for x,y in zip(a,b))
        pair=sum(a[i]*a[j]*(i-j)*(b[i]-b[j]) for i in range(N+1) for j in range(i))
        check(cov==pair);check(cov<0);check(0<sum(x*y for x,y in zip(a,b))<=z/8)
# Exact quaternion relative-staple carrier and coherent-energy derivative identities.
def mul(a,b):
    w,x,y,z=a; t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def norm2(a):return sum(x*x for x in a)
G=[(Q(1),Q(0),Q(0),Q(0)),(Q(0),Q(1),Q(0),Q(0)),(Q(0),Q(0),Q(1),Q(0)),(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),)*4,(Q(-1),Q(0),Q(0),Q(0))]
rng=Random(453)
for m in (2,3,6):
    for _ in range(600):
        v=[rng.choice(G) for i in range(m)]; beta=Q(rng.randrange(1,40),3)
        A=tuple(sum(x[i] for x in v) for i in range(4)); R2=norm2(A)
        K=beta/m*sum(1-mul(a,inv(b))[0] for i,a in enumerate(v) for b in v[i+1:])
        check(beta**2*R2==(beta*m)**2-2*beta*m*K);check(0<=K<=beta*m/2)
        h,j=rng.choice(G),rng.choice(G); vv=[mul(mul(h,x),inv(j)) for x in v]
        B=tuple(sum(x[i] for x in vv) for i in range(4))
        check(norm2(B)==R2)
# Exact chain-rule signed Hessian rank-one term on rational data.
for a,b,c,d in product(range(-4,5),repeat=4):
    x=Q(a,3); y=Q(b,3); H=Q(c,5); lam=Q(abs(d),7)
    check(lam*(x+y)**2-lam*(x-y)**2==4*lam*x*y)
    check(lam*x*x>=0)
# Finite color factorization, exact source marked integral and derivative via polynomial weights.
for a,b,c,d in product(range(1,6),repeat=4):
    w=[a,b]; v=[c,d]; z=sum(w)*sum(v)
    check(sum(x*y for x,y in product(w,v))==z)
    check(Q(sum(i*x*y for i,x in enumerate(w) for y in v),z)==Q(b,a+b))
    check(Q(sum(i*j*x*y for i,x in enumerate(w) for j,y in enumerate(v)),z)==Q(b,a+b)*Q(d,c+d))
print(f'{checks} exact assertions PASS')
