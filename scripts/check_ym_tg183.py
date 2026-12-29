"""TG183 compact homogeneous rotor and periodic center-selection checks.
Exact algebra and finite lattice incidence, not a full Wilson spectral proof.
"""
import itertools as it
import sympy as s
from fractions import Fraction as Q
import random
n=0
def ck(b):
    global n
    assert b
    n+=1

def mul(a,b):
    v=s.Matrix(a[1:]); w=s.Matrix(b[1:]); return [a[0]*b[0]-v.dot(w),*(a[0]*w+b[0]*v+v.cross(w))]
def inv(a): return [a[0],*[-v for v in a[1:]]]
def quat(t):
    t=s.Matrix(t); z=1+t.dot(t); return [(1-t.dot(t))/z,*[2*x/z for x in t]]
rng=random.Random(183)
for _ in range(96):
    a=quat([s.Rational(rng.randrange(-5,6),4) for i in range(3)])
    b=quat([s.Rational(rng.randrange(-5,6),4) for i in range(3)])
    c=mul(mul(mul(a,b),inv(a)),inv(b)); v=s.Matrix(a[1:]); w=s.Matrix(b[1:]); z=v.cross(w)
    ck(1-c[0]==2*z.dot(z))
    ck(sum(x*x for x in c)==1)
    ck(mul([-x for x in a],b)==[-x for x in mul(a,b)])
# S^3 projected gradient: w=y1^2+y2^2, grad_S w=grad w -2w y.
y=s.Matrix(s.symbols('y0:4')); w=y[1]**2+y[2]**2; norm=y.dot(y)
g=s.Matrix([s.diff(w,t) for t in y]); gs=g-2*w*y
ck(s.expand(gs.dot(gs)-4*w*(1-w)-4*w*w*(norm-1))==0)
a,t=s.symbols('alpha t', nonnegative=True)
# completion of square after the spherical divergence 4-8w.
ck(s.expand(a*(4-8*w)-4*a*a*w*(1-w)+(4*a*a+8*a)*w-4*a-4*a*a*w*w)==0)
# exact rational examples t^2=4 alpha^2+8 alpha, pointwise potential bound.
for i,j in it.product(range(1,30),range(21)):
    a=Q(i,7); w=Q(j,20); t2=4*a*a+8*a
    ck(a*(4-8*w)-4*a*a*w*(1-w)+t2*w>=4*a)
# Literal periodic spacetime plaquettes are center neutral under each spatial cut.
for L in (2,3,4):
    dims=(L,L,L,2); sites=list(it.product(*(range(d) for d in dims)))
    def shift(x,i): return tuple((v+int(k==i))%dims[k] for k,v in enumerate(x))
    def sign(x,i,j): return -1 if i==j and x[i]==dims[i]-1 else 1
    for x in sites:
        for i,j in it.combinations(range(4),2):
            for cut in range(3):
                ck(sign(x,i,cut)*sign(shift(x,i),j,cut)*sign(shift(x,j),i,cut)*sign(x,j,cut)==1)
    for i,j in it.product(range(3),repeat=2):
        x=(0,0,0,0); p=1
        for _ in range(L): p*=sign(x,i,j); x=shift(x,i)
        ck(p==(-1 if i==j else 1))
# Character orthogonality and rank-one sector weights for Z2^3.
chars=list(it.product((0,1),repeat=3))
for p,q in it.product(chars,repeat=2):
    ck(sum((-1)**sum((a+b)*x for a,b,x in zip(p,q,g)) for g in chars)==(8 if p==q else 0))
# Dilation: kinetic and quartic balance at t^(-1/3).
z=s.symbols('z',positive=True); scale=z**s.Rational(-1,3)
ck(s.simplify(scale**-2-z**2*scale**4)==0)
# Original-normalization mixture: static sector means cancel in zero-sum
# filters; sector-changing matrix elements are absent for neutral marks.
for N in (12,16,20):
    ks=[]; hs=[]; zs=[]; ms=[]
    for j in range(8):
        K=s.diag(s.Rational(j+9,18),s.Rational(j+3,20))
        H=s.Matrix([[j+1,s.Rational(j+2,7)],[s.Rational(j+2,7),-j]])
        Z=s.trace(K**N); ks.append(K); hs.append(H); zs.append(Z)
        ms.append(s.trace(K**N*H)/Z)
    Z=sum(zs); weights=[z/Z for z in zs]; mean=sum(w*m for w,m in zip(weights,ms))
    static=sum(w*m*m for w,m in zip(weights,ms))-mean*mean
    full=[]; each=[]
    for t in range(2,N-1):
        raw=[s.trace(K**t*H*K**(N-t)*H)/z for K,H,z in zip(ks,hs,zs)]
        loc=[r-m*m for r,m in zip(raw,ms)]
        val=sum(w*r for w,r in zip(weights,raw))-mean*mean
        ck(val==sum(w*c for w,c in zip(weights,loc))+static)
        full.append(val); each.append(loc)
    for filt in ([1,-2,1],[1,-4,6,-4,1]):
        v=sum(c*x for c,x in zip(filt,full))
        v2=sum(w*sum(c*row[j] for c,row in zip(filt,each)) for j,w in enumerate(weights))
        ck(v==v2); ck(v>=0)
print(f'PASS {n} exact rational/symbolic/incidence assertions')
