"""Exact incidence, mixed trace derivative and conditional dual controls (not Wilson integration)."""
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from random import Random

checks=0
def check(x):
    global checks
    assert x
    checks+=1

def step(x,j,s,L):
    y=list(x); y[j]=(y[j]+s)%L[j]; return tuple(y)

def stars(x,i,L):
    # Each staple goes from x+i to x; positive link with orientation sign.
    y=step(x,i,1,L)
    for j in range(len(L)):
        if j==i:continue
        p=step(x,j,1,L); q=step(y,j,1,L)
        yield ((y,j,1),(p,i,-1),(x,j,-1))
        p=step(x,j,-1,L); q=step(y,j,-1,L)
        yield ((q,j,-1),(p,i,-1),(p,j,1))

# Exhaust actual periodic stencils, including odd and mixed periods.
for L in [(5,5,5),(5,6,7),(6,6,6),(5,5,5,5),(5,6,5,6),(6,6,6,6)]:
    d=len(L); roots=list(product(*(range(n) for n in L))); inv=defaultdict(set); ss={}
    for x in roots:
        for i in range(d):
            e=(x,i); s=list(stars(x,i,L)); ss[e]=s
            for V in s:
                for y,j,_ in V:inv[y,j].add(e)
    for e,s in ss.items():
        x,i=e;j=(i+1)%d; minus=(step(x,j,-1,L),i); plus=(step(x,j,1,L),i)
        check(inv[minus]&inv[plus]=={e})
        check(sum(any((y,k)==minus for y,k,_ in V) for V in s)==1)
        check(sum(any((y,k)==plus for y,k,_ in V) for V in s)==1)
        check(not any({minus,plus}<={(y,k) for y,k,_ in V} for V in s))
        # No original plaquette contains both probes.
        check(plus not in {(y,k) for V in ss[minus] for y,k,_ in V})
        # Connecting two-step transverse path has neither probe.
        check(not {minus,plus}&{(minus[0],j),(x,j)})
# Period four aliases the midpoint, so the >=5 admission is substantive.
L=(4,4,4); x=(0,0,0); i=0;j=1
p=(step(x,j,1,L),i); m=(step(x,j,-1,L),i)
found=[]
for y in product(range(4),repeat=3):
    for k in range(3):
        if {p,m}<={(z,l) for V in stars(y,k,L) for z,l,_ in V}:found.append((y,k))
check(len(found)==2)

# Rational SU2 mixed derivatives: both inverse/positive probe factors aligned
# by actual two-step transport. Mixed coefficient of -Re tr is Re(v^2 W).
def mul(a,b):
    w,x,y,z=a;t,u,v,r=b
    return (w*t-x*u-y*v-z*r,w*u+x*t+y*r-z*v,w*v-x*r+y*t+z*u,w*r+x*v-y*u+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def neg(a):return tuple(-x for x in a)
def prod(*args):
    s=(Q(1),Q(0),Q(0),Q(0))
    for a in args:s=mul(s,a)
    return s
I=(Q(1),Q(0),Q(0),Q(0)); basis=[(Q(0),Q(1),Q(0),Q(0)),(Q(0),Q(0),Q(1),Q(0)),(Q(0),Q(0),Q(0),Q(1))]
G=[I,neg(I),*basis,(Q(3,5),Q(4,5),Q(0),Q(0)),(Q(1,2),)*4]
rng=Random(471)
for _ in range(1600):
    u,v,t,r=[rng.choice(G) for _ in range(4)]
    W=prod(inv(u),t,v,inv(r)); mixed=Q(0)
    for a in basis:
        b=prod(inv(t),a,t)
        # derivative of U_-^-1 is -U_-^-1 a; derivative of U_+ is b U_+.
        raw=prod(inv(u),neg(a),t,b,v,inv(r)); mixed-=raw[0]
        check(-raw[0]==prod(inv(u),mul(a,a),t,v,inv(r))[0])
    check(mixed==-3*W[0])
# Conditional product contact Gram and dual coefficient lower bound.
for a,b,c,d in product(range(1,6),repeat=4):
    px=Q(a,a+b);py=Q(c,c+d)
    E=Q(0); pair=Q(0); var=Q(0); mh=Q(0)
    for x,y in product((0,1),repeat=2):
        prob=(px if x else 1-px)*(py if y else 1-py)
        h=(x-px)*(y-py); f=3*x*y-2*x+4*y
        E+=prob*f;var+=prob*f*f;mh+=prob*h*h;pair+=prob*f*h
    check(pair==3*mh);check((var-E*E)*mh>=pair*pair)
print(f'{checks} exact assertions PASS')
