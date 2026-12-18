"""Mixed opposite-link differentiation in the original Wilson plaquette inventory.
Exact algebra and incidence only; not a continuum mass-gap test.
"""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as Q
import sympy as s

checks = 0
def check(x):
    global checks
    assert x
    checks += 1

def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)

def norm2(a): return sum(x*x for x in a)
def re4(a,b,c,d): return mul(mul(mul(a,b),c),d)[0]
axes=[tuple(int(i==j) for i in range(4)) for j in (1,2,3)]
A=s.symbols('a0:4',real=True); V=s.symbols('v0:4',real=True)
h=s.Matrix(3,3,lambda i,j:-re4(axes[i],A,axes[j],V))
check(s.expand(sum(x*x for x in h)-2*norm2(A)*norm2(V)-mul(A,V)[0]**2)==0)
# A generator on either link has unit quaternion norm; repeated derivatives
# multiply by another unit generator, not by an exterior-dependent score.
for e in axes:
    check(mul(e,e)==(-1,0,0,0))
    for z in axes: check(s.expand(norm2(mul(mul(e,A),z))-norm2(A))==0)

# Literal 4D plaquette incidence, with a middle time slice and the original
# six spatial colours (direction and parity in the two transverse axes).
for n in (4,6):
    L=(4,n,n,n)
    sites=list(product(*(range(k) for k in L)))
    def step(x,i):return tuple((v+(j==i))%L[j] for j,v in enumerate(x))
    def colour(e):
        x,i=e
        return i,sum(x[j] for j in (1,2,3) if j!=i)%2
    inv=defaultdict(list); spatial=[]; allp=[]
    for x in sites:
        for i,j in combinations(range(4),2):
            edges=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            p=len(allp);allp.append(edges)
            for e in edges: inv[e].append(p)
            if i>0:
                spatial.append(p)
                check(len({colour(e) for e in edges})==4)
    for p in spatial:
        a,b,c,d=allp[p]
        for e,o in ((a,c),(c,a),(b,d),(d,b)):
            check(set(inv[e])&set(inv[o])=={p})
            check(len(inv[e])==6)
            check(colour(e)[0]==colour(o)[0] and colour(e)[1]!=colour(o)[1])
    spatial_set=set(spatial)
    for e,ps in inv.items():
        if e[1]>0:check(sum(p in spatial_set for p in ps)==4)

# Exact general-group near-identity comparator in the fundamental SU(N)
# real normalized Hilbert-Schmidt metric. The mixed derivative at I is
# the negative trace metric on two anti-Hermitian generators.
for n in (2,3,4):
    basis=[]
    for i,j in combinations(range(n),2):
        E=s.zeros(n);E[i,j]=1;E[j,i]=-1;basis.append(s.sqrt(s.Rational(n,2))*E)
        E=s.zeros(n);E[i,j]=s.I;E[j,i]=s.I;basis.append(s.sqrt(s.Rational(n,2))*E)
    for k in range(1,n):
        E=s.diag(*([s.I]*k+[-k*s.I]+[0]*(n-k-1)))
        basis.append(s.sqrt(s.Rational(n,k*(k+1)))*E)
    check(len(basis)==n*n-1)
    rot=s.eye(n);rot[0,0]=s.Rational(3,5);rot[0,1]=s.Rational(4,5);rot[1,0]=-s.Rational(4,5);rot[1,1]=s.Rational(3,5)
    check(rot*rot.H==s.eye(n) and rot.det()==1)
    H=s.Matrix(len(basis),len(basis),lambda i,j:s.simplify(-s.re(s.trace(basis[i]*rot*basis[j]*rot.H))/n))
    check((H*H.T).applyfunc(s.simplify)==s.eye(len(basis)))
    check(s.simplify(sum(x*x for x in H))==n*n-1)

# Rational envelope for SU2: 1+beta+2 sqrt(6 beta)+sqrt(108) beta <=20 beta
# for beta>=1, using sqrt(6)<5/2 and sqrt(108)<11.
check(Q(5,2)**2>6 and 11**2>108)
check(1+1+5+11<=20)
check(Q(2,9*20)==Q(1,90))
check(Q(1,12)*Q(1,90)**2==Q(1,97200))
print('PASS',checks,'exact symbolic, arithmetic and original incidence controls')
