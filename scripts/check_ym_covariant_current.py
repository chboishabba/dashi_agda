from fractions import Fraction as Q
from itertools import product
from math import isqrt

checks = 0

def check(p):
    global checks
    assert p
    checks += 1

# Quaternion products are exact; real quaternion trace is normalized SU(2) trace.
def mul(a,b):
    x,y,z,w=a; r,s,t,u=b
    return (x*r-y*s-z*t-w*u, x*s+y*r+z*u-w*t,
            x*t-y*u+z*r+w*s, x*u+y*t-z*s+w*r)

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def re(*a):
    p=(Q(1),Q(0),Q(0),Q(0))
    for q in a: p=mul(p,q)
    return p[0]

def dot(a,b): return sum(x*y for x,y in zip(a,b))

I=(Q(1),Q(0),Q(0),Q(0))
V=[(Q(0),Q(x),Q(y),Q(z)) for x,y,z in product((-1,0,1),repeat=3)]
P=[I,scale(-1,I),(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),Q(1,2),Q(1,2),Q(1,2))]
for p in P:
    for v,w,j in product(V[::3],repeat=3):
        d=sub(v,w)
        a=-re(v,v,p)-re(p,w,w)+2*re(v,p,w)
        b=re(v,p,j)-re(p,w,j)
        check(a == -re(d,d,p)-re(sub(mul(v,w),mul(w,v)),p))
        check(b == re(p,j,d)+re(p,sub(mul(j,w),mul(w,j))))
        if p == I:
            check(a == dot(d,d))
            check(b == -dot(d,j))

# Exact soft-band split and ridge comparison; include arbitrary soft excess.
for n in range(2,15):
    kappa=Q(1,n**4); eta=Q(1,n); eps=Q(1,isqrt(n)+1)
    for lam in (kappa/2,kappa,2*kappa,eps,2*eps,Q(1)):
        for g in (Q(0),Q(1,3),Q(1),Q(24)):
            loss=g*eta/(lam+eta)
            soft=g if lam<=kappa else Q(0)
            if lam<=kappa: check(abs(loss-soft)<=g*kappa/eta)
            elif lam>eps: check(loss<=g*eta/(eps+eta))
            else: check(loss<=g)

# Small raw mixed defect is not a small inverse-weighted defect.
for n in range(1,100):
    a=Q(1,n*n); b=Q(1,n)
    check(b*b/a==1)
    check(b*b/(a+Q(1,n))==Q(1,n+1))

print(f'{checks} exact assertions PASS')
