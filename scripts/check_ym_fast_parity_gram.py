"""Exact rational controls for the antipodal fast-chart relative Gram.
Finite algebra only; no continuous Wilson integration or gap certificate.
"""
from fractions import Fraction as Q
from random import Random
from math import factorial
rng = Random(185184)
checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def avg(w,x): return dot(w,x)
def cov(w,x,y): return avg(w,[a*b for a,b in zip(x,y)])-avg(w,x)*avg(w,y)

for _ in range(240):
    n=rng.randrange(2,9)
    q=[Q(rng.randrange(1,9)) for i in range(n)]
    q=[x/sum(q) for x in q]
    a=[Q(rng.randrange(5,16),10) for i in range(n)]
    r=[x/avg(q,a) for x in a]
    t=[Q(rng.randrange(-7,8),10) for i in range(n)]
    m=max(map(abs,t)); lo=min(r); hi=max(r)
    w=[q[i]*r[i]*(1+s*t[i])/2 for i in range(n) for s in (1,-1)]
    check(sum(w)==1)
    p=[q[i]/2 for i in range(n) for s in (1,-1)]
    E=[Q(rng.randrange(-9,10)) for i in range(n)]
    O=[Q(rng.randrange(-9,10)) for i in range(n)]
    ee=[x for x in E for s in (1,-1)]
    oo=[x*s for x in O for s in (1,-1)]
    qr=[x*y for x,y in zip(q,r)]
    oddmean=avg(qr,[x*y for x,y in zip(t,O)])
    ev=cov(w,ee,ee); ov=cov(w,oo,oo); cross=cov(w,ee,oo)
    ev0=cov(q,E,E); ov0=avg(q,[x*x for x in O])
    check(ev==cov(qr,E,E))
    check(ov==avg(qr,[x*x for x in O])-oddmean**2)
    check(cross==cov(qr,E,[x*y for x,y in zip(t,O)]))
    check(lo*ev0<=ev<=hi*ev0)
    check(lo*(1-m*m)*ov0<=ov<=hi*ov0)
    check(cross**2<=m*m*ev*avg(qr,[x*x for x in O]))
    check(cross**2<=m*m*hi*hi*ev0*ov0)
    for c,d in [(1,1),(1,-1),(2,3),(0,1),(1,0)]:
        f=[c*x+d*y for x,y in zip(ee,oo)]
        v=cov(w,f,f); v0=cov(p,f,f)
        check(lo*(1-m)*v0<=v<=hi*(1+m)*v0)
        check(v==c*c*ev+d*d*ov+2*c*d*cross)
    # Exact total covariance after restoring the excluded chart.
    lam=Q(rng.randrange(1,10),10)
    mw=avg(w,ee); extra=Q(rng.randrange(-9,10))
    mix=[lam*x for x in w]+[1-lam]
    check(cov(mix,ee+[extra],ee+[extra])==lam*ev+lam*(1-lam)*(mw-extra)**2)

# Formal Taylor coefficients of products of four quaternion exponentials.
def mul(a,b):
    x,y,z,w=a; A,B,C,D=b
    return (x*A-y*B-z*C-w*D,x*B+y*A+z*D-w*C,x*C-y*D+z*A+w*B,x*D+y*C-z*B+w*A)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(x*s for x in a)
I=(Q(1),Q(0),Q(0),Q(0)); zero=(Q(0),)*4
units=[I,(0,1,0,0),(0,0,1,0),(0,0,0,1),(Q(1,2),)*4]
for _ in range(160):
    Y=[tuple([Q(0)]+[Q(rng.randrange(-3,4),4) for j in range(3)]) for i in range(4)]
    B=[rng.choice(units) for i in range(4)]
    # l1 norm upper bounds quaternion Euclidean norm; multiplication by B is isometric.
    cap=sum(sum(map(abs,y)) for y in Y)
    prod=[I]+[zero]*4
    for y,b in zip(Y,B):
        coeff=[I]
        for k in range(1,5):coeff.append(scale(mul(coeff[-1],y),Q(1,k)))
        coeff=[mul(x,b) for x in coeff]
        prod=[__import__('functools').reduce(add,[mul(prod[i],coeff[k-i]) for i in range(k+1)],zero) for k in range(5)]
    for k in range(5):check(abs(prod[k][0])<=cap**k/Q(factorial(k)))
# Flat even tilt with maximal odd mixing demonstrates linear cross term.
q=[Q(1,2),Q(1,2)]; E=[-1,1]; O=[1,1]; t=[Q(-1,5),Q(1,5)]
check(cov(q,E,[x*y for x,y in zip(t,O)])==Q(1,5))
# A chart that does not see the physical slow mark gives no positive floor.
for n in (4,8,16,32,64):
    a=Q(1,n); y=(1-a*a)**n
    check((1-y)**2/y<=a*a/(1-a))
print(f'PASS: {checks} exact rational assertions')
