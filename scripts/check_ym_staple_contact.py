"""Finite exact controls of staple decomposition and conditional contact budgets."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from random import Random

checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def mul(a,b):
    x,y,z,w=a; r,s,t,u=b
    return (x*r-y*s-z*t-w*u,x*s+y*r+z*u-w*t,x*t-y*u+z*r+w*s,x*u+y*t-z*s+w*r)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(c,a): return tuple(c*x for x in a)
def n2(a): return sum(x*x for x in a)
def deficit(a): return 1-a[0]
I=(Q(1),Q(0),Q(0),Q(0)); Z=scale(0,I)
G=[I,scale(-1,I),(Q(0),Q(1),Q(0),Q(0)),(Q(0),Q(0),Q(1),Q(0)),(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),)*4]
for m in (2,3,4,6):
    rng=Random(440+m)
    for trial in range(800):
        vs=[rng.choice(G) for _ in range(m)]
        s=Z
        for v in vs:s=add(s,v)
        avg=scale(Q(1,m),s)
        pairs=sum((deficit(mul(v,conj(w))) for i,v in enumerate(vs) for w in vs[i+1:]),Q(0))
        check(2*pairs==m*m-n2(s))
        for u in G:
            x=sum(deficit(mul(u,v)) for v in vs)
            k=pairs/m
            check(x==k+Q(m,2)*n2(sub(u,conj(avg))))
            check(0<=k<=x)
            check(pairs<=m*x)
            # Pair loops transform by common conjugation under endpoint gauges.
            h,j=G[4],G[3]
            vv=[mul(mul(j,v),conj(h)) for v in vs]
            pp=sum((deficit(mul(v,conj(w))) for i,v in enumerate(vv) for w in vv[i+1:]),Q(0))
            check(pp==pairs)
# Exact SU2 radial virial identity, t in [-1,1], kappa=beta*r.
for beta,r,t in product(range(1,16),[Q(1,2),Q(1),Q(3),Q(6)], [Q(i,10) for i in range(-10,11)]):
    kap=beta*r; y=kap*(1-t)
    h=kap*(1-t*t)/2-Q(3,2)*t
    check(h==y-Q(3,2)+(3*y-y*y)/(2*kap))
# Exact conditional mean replacement and independent-color centered error.
# An arbitrary shared spectator w, then independent two-point variables x,y.
for a,b,c,d in product(range(1,7),repeat=4):
    ww={0:Q(2,5),1:Q(3,5)}
    tot=Q(0); separate=Q(0); contact=Q(0)
    for w,pw in ww.items():
        px=Q(a+w,a+b+2*w); py=Q(c+w,c+d+2*w)
        for x,y in product((0,1),repeat=2):
            p=pw*(px if x else 1-px)*(py if y else 1-py)
            ex=Q(3)*(x-px); ey=Q(5)*(y-py)
            tot+=p*(ex+ey)**2; separate+=p*(ex**2+ey**2); contact+=p*ex*(w+2*y)
    check(tot==separate);check(contact==0)
# All-group ambient chord identity checked on exact real orthogonal SO(3) reps.
def mm(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)) for i in range(3))
def tr(a): return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))
def mn2(a): return sum(x*x for row in a for x in row)/3
def ms(a,b):return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))
SO=[((Q(1),Q(0),Q(0)),(Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(1))),((Q(3,5),Q(-4,5),Q(0)),(Q(4,5),Q(3,5),Q(0)),(Q(0),Q(0),Q(1))),((Q(1),Q(0),Q(0)),(Q(0),Q(0),Q(-1)),(Q(0),Q(1),Q(0)))]
for vs in product(SO,repeat=4):
    avg=tuple(tuple(sum(v[i][j] for v in vs)/4 for j in range(3)) for i in range(3))
    for u in SO:
        x=sum(mn2(ms(u,tr(v)))/2 for v in vs)
        k=sum(mn2(ms(v,w)) for i,v in enumerate(vs) for w in vs[i+1:])/8
        check(x==k+2*mn2(ms(u,tr(avg))))
print(f'{checks} exact assertions PASS')
