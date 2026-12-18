"""Exact rational checks of P98 reference boundary response; not Wilson dynamics."""
from itertools import combinations, product, permutations
from math import prod
from random import Random
import sympy as S

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

# Literal singleton and star incidence, tree-independent orthogonal projection.
for n, edges in [(2,[(0,1)]*6),(8,[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2])]:
    B=S.Matrix([[int(i==v)-int(j==v) for v in range(1,n)] for i,j in edges])
    P=S.eye(len(edges))-B*(B.T*B).inv()*B.T
    ck(P*B==S.zeros(len(edges),n-1)); ck(P*P==P); ck(P.T==P)
    ck(S.trace(P)==len(edges)-n+1)

# Independent standard Gaussian coordinates z (retained) and v (fibre).
rng=Random(984086)
z,v=S.symbols('z v'); Z=(z,v)
def moment(k): return 0 if k%2 else prod(range(1,k,2))
def E(f, axes=Z):
    p=S.Poly(f,*axes)
    return S.expand(sum(c*prod(moment(k) for k in deg) for deg,c in p.terms()))
def ip(a,b): return (a.T*b)[0]
for _ in range(12):
    n=6
    # Rational orthonormal frame from two exact Householder reflections.
    H=S.eye(n)
    for j in range(2):
        a=S.Matrix([rng.randint(-3,3) for i in range(n)])
        if ip(a,a): H=H*(S.eye(n)-2*a*a.T/ip(a,a))
    A=H[:,0]; B=H[:,1]; P=B*B.T; K=A*A.T+B*B.T
    ck(P*K==P); ck(P*P==P); ck(K*K==K)
    Y=A*z+B*v
    # Local even quadratic plus quartic, bounded overlap on a cycle.
    w=[S.Rational(rng.randint(-3,3),3) for i in range(n)]
    h=S.Matrix([rng.randint(-2,2) for i in range(n)])
    x=S.symbols('x:6')
    terms=[(x[i]+x[(i+1)%n])**4+(x[i]-x[(i+1)%n])**2 for i in range(n)]
    U=sum(a*b for a,b in zip(w,terms)); grad=S.Matrix([S.diff(U,a) for a in x]); Hess=grad.jacobian(x)
    sub=dict(zip(x,Y)); gy=grad.subs(sub,simultaneous=True); hy=Hess.subs(sub,simultaneous=True)
    u=U.subs(sub,simultaneous=True); score=ip(h,Y)
    cov=E(u*score,(v,))-E(u,(v,))*E(score,(v,))
    g=E(ip(P*h,gy),(v,)); ck(S.expand(cov-g)==0)
    ck(E(g)==0)
    ck(E(g*g)<=E(ip(K*hy*P*h,K*hy*P*h)))
    # Conditional mean derivative along the orthogonal Schur direction.
    dm=E(ip((K-P)*h,gy),(v,))
    direct=E(ip(K*h,gy),(v,)); ck(S.expand(dm-direct+cov)==0)
    ck(E(dm)==0)
    ck(E(u*u)-E(u)**2<=E(ip(K*gy,K*gy)))

# Exact finite adjoint orbit averaging: signed coordinate permutations
# in SO(3), the octahedral subgroup of the SU2 adjoint action.
rots=[]
for p in permutations(range(3)):
    for signs in product((-1,1),repeat=3):
        R=S.zeros(3)
        for i,j in enumerate(p): R[i,j]=signs[i]
        if R.det()==1: rots.append(R)
ck(len(rots)==24); ck(sum(rots,S.zeros(3))==S.zeros(3))
for _ in range(80):
    a,b,c,d=[S.Matrix([rng.randint(-4,4) for j in range(3)]) for i in range(4)]
    f=[ip(a,R*b)+ip(c,R*d) for R in rots]
    ck(sum(f)==0)
    g=[ip(a,R*d) for R in rots]
    ck(sum(g)==0)
    ck(sum(x*y for x,y in product(f,g))==0)
    ck(sum(x*x for x in f)<=24*2*(ip(a,a)*ip(b,b)+ip(c,c)*ip(d,d)))
print(f'{checks} exact assertions PASS')
