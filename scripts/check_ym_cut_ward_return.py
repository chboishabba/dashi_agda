#!/usr/bin/env python3
"""Original cut-star cross return, Haar Ward cancellation, and partial Higgs inverse."""
from fractions import Fraction as F
from itertools import product
from random import Random
import math
import sympy as S
from scipy.integrate import quad
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
# Same partial heavy determinant and original tree branch; backward only.
x=S.symbols('x', real=True)
v=-S.Rational('0.00090774')*x+S.Rational(3,4)*x*x+sum((8-c*x)**2*(S.log((8-c*x)/8)-S.Rational(3,2))/(64*S.pi**2) for c in (4,16))
x0=S.Rational('0.0246')**2
C=S.Rational('0.0145485287463851')
dc=C-S.Rational(3,4)
da=-S.diff(v,x).subs(x,x0)-2*dc*x0
ck(S.simplify(S.diff(v+da*x+dc*x*x,x).subs(x,x0))==0)
ck(S.simplify(S.diff(v+da*x+dc*x*x,x,2).subs(x,0)/2-C)==0)
dc_loc=C-S.diff(v,x,2).subs(x,x0)/2
da_loc=-S.diff(v,x).subs(x,x0)-2*dc_loc*x0
ck(S.simplify(S.diff(v+da_loc*x+dc_loc*x*x,x).subs(x,x0))==0)
ck(S.simplify(S.diff(v+da_loc*x+dc_loc*x*x,x,2).subs(x,x0)/2-C)==0)
print('inverse Taylor A,C',float(da),float(dc),'local curvature A,C',float(da_loc),float(dc_loc))
# Literal SU2 staple geometry. q, v are unit quaternion axes or rational points.
rng=Random(369)
axes=[tuple(int(i==j) for i in range(4)) for j in range(4)]
qs=axes+[tuple(-x for x in q) for q in axes]+[(F(1,2),)*4,(F(1,2),F(-1,2),F(1,2),F(-1,2))]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(*a):return tuple(map(sum,zip(*a)))
def sc(w,a):return tuple(w*x for x in a)
def tan(q,a):return add(a,sc(-dot(q,a),q))
for i in range(256):
    q=rng.choice(qs); vs=[rng.choice(qs) for _ in range(6)]
    s,b=F(rng.randrange(0,5)),F(rng.randrange(1,6)); B=4*s+2*b
    r0=add(*(sc(s,u) for u in vs[:4])); rp=sc(b,vs[4]); rm=sc(b,vs[5]); r=add(r0,rp,rm)
    hp=add(sc(F(1,2),r0),rp); hm=add(sc(F(1,2),r0),rm)
    Sp=tan(q,hp); Sm=tan(q,hm); T=tan(q,r)
    Xp=B/2-dot(q,hp); Xm=B/2-dot(q,hm); X=B-dot(q,r)
    Q=2*B*X-dot(T,T); qp=2*B*Xp-dot(Sp,Sp); qm=2*B*Xm-dot(Sm,Sm)
    ck(X==Xp+Xm); ck(Q==qp+qm-2*dot(Sp,Sm))
    lp=dot(Sp,Sp)-3*dot(q,hp); lm=dot(Sm,Sm)-3*dot(q,hm)
    ck(qp==(2*B+3)*Xp-3*B/2-lp)
    ck(Q==(2*B+3)*X-3*B-lp-lm-2*dot(Sp,Sm))
# Conditional half-law algebra at fixed cut; two independent reflected halves.
for i in range(80):
    raw=[rng.randrange(1,8) for _ in range(5)]; p=[F(z,sum(raw)) for z in raw]
    V=[F(rng.randrange(-5,6),3) for _ in p]
    T=[tuple(F(rng.randrange(-4,5),2) for _ in range(3)) for _ in p]
    X=[F(rng.randrange(0,7),3) for _ in p]; B=F(10)
    E=lambda vs:sum(w*z for w,z in zip(p,vs))
    f=E(V); a=tuple(E([t[k] for t in T]) for k in range(3)); b=tuple(E([v*t[k] for v,t in zip(V,T)]) for k in range(3))
    q=[2*B*x-dot(t,t) for x,t in zip(X,T)]
    cross=sum(p[j]*p[k]*V[j]*V[k]*dot(T[j],T[k]) for j,k in product(range(5),repeat=2))
    ck(cross==dot(b,b))
    direct=sum(p[j]*p[k]*V[j]*V[k]*(q[j]+q[k]-2*dot(T[j],T[k])) for j,k in product(range(5),repeat=2))
    ck(direct==2*f*E([v*z for v,z in zip(V,q)])-2*dot(b,b))
# Continuous Haar Ward diagnostic: fixed sum of six staples r, q.Haar S3.
# z=k cos(theta), |T|^2=k^2 sin^2(theta). Haar Laplacian integration zero.
for B,k in [(2,.2),(2,2),(10,1),(10,7),(30,30),(100,98)]:
    den=quad(lambda th:math.sin(th)**2*math.exp(k*(math.cos(th)-1)),0,math.pi,epsabs=1e-12)[0]
    def E(fn):return quad(lambda th:math.sin(th)**2*math.exp(k*(math.cos(th)-1))*fn(th),0,math.pi,epsabs=1e-12)[0]/den
    ck(abs(E(lambda th:k*k*math.sin(th)**2-3*k*math.cos(th)))<1e-8)
    q=E(lambda th:2*B*(B-k*math.cos(th))-k*k*math.sin(th)**2)
    ck(abs(q-((2*B+3)*E(lambda th:B-k*math.cos(th))-3*B))<1e-8)
# Fixed transfer: common padding cannot pay a relative norm bound for same mode.
for j in range(1,18):
    r=F(1,2); f=r**j; ret=3*f
    ck(ret/f==3)
    # even beta^-1 log beta tends to zero; quantitative integral upper bound
    B=F(j+1); ck(B**-2<=B**-1)
# Exact prefix revelation on a correlated globally sign-symmetric pair law.
# Conditional odds include the complete suffix partition, not bare local fields.
for trial in range(24):
    n=4; states=list(product((-1,1),repeat=n)); w={}; U={}; V={}
    for a in states:
        if a[0]==1:
            b=tuple(-x for x in a); w[a]=w[b]=rng.randrange(1,13)
            U[a]=F(rng.randrange(-7,8),3); U[b]=-U[a]
            V[a]=F(rng.randrange(-7,8),5); V[b]=-V[a]
    Z=sum(w.values())
    def stats(p):
        st=[a for a in states if a[:len(p)]==p]; z=sum(w[a] for a in st)
        return z,sum(w[a]*U[a] for a in st)/z,sum(w[a]*V[a] for a in st)/z
    total=F(0)
    for k in range(n):
        for p in product((-1,1),repeat=k):
            z,u,v=stats(p); za,ua,va=stats(p+(1,)); zb,ub,vb=stats(p+(-1,))
            prob=F(za,z); susc=4*prob*(1-prob)
            delta=F(z,Z)*susc*(ua-ub)*(va-vb)/4
            ck(delta==F(za,Z)*(ua-u)*(va-v)+F(zb,Z)*(ub-u)*(vb-v))
            total+=delta
    ck(total==sum(F(w[a],Z)*U[a]*V[a] for a in states))
print(N,'checks PASS')
