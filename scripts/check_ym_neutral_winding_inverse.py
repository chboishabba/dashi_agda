from fractions import Fraction as F
from itertools import product
from random import Random

one=(F(1),F(0),F(0),F(0))
minus=tuple(-v for v in one)

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
    w,x,y,z=a; t,u,v,s=b
    return (w*t-x*u-y*v-z*s,w*u+x*t+y*s-z*v,w*v-x*s+y*t+z*u,w*s+x*v-y*u+z*t)
def prod(seq):
    ans=one
    for v in seq: ans=mul(ans,v)
    return ans

def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def cross(a,b): return (a[2]*b[3]-a[3]*b[2],a[3]*b[1]-a[1]*b[3],a[1]*b[2]-a[2]*b[1])
def stereographic(v):
    s=dot(v,v); den=1+s
    return ((1-s)/den,*(2*x/den for x in v))

rng=Random(369); count=0
qs=[one,minus]+[stereographic(tuple(F(rng.randint(-4,4),rng.randint(1,5)) for _ in range(3))) for _ in range(32)]
for a,b in product(qs,repeat=2):
    assert dot(a,a)==dot(b,b)==1
    x,y,z=a[0],b[0],mul(a,b)[0]; c2=dot(cross(a,b),cross(a,b)); S=x*x+y*y+z*z
    assert 1+2*x*y*z-S==c2
    assert 2*S>=1-c2
    comm=prod((a,b,conj(a),conj(b)))
    assert dot(sub(comm,one),sub(comm,one))==4*c2
    count+=3
    for s,t in product((1,-1),repeat=2):
        aa=tuple(s*v for v in a); bb=tuple(t*v for v in b)
        assert (aa[0],bb[0],mul(aa,bb)[0])==(s*x,t*y,s*t*z)
        count+=1

# Literal periodic rectangle telescoping chord bound and center-seam invariance.
for L in (3,4,6):
    for trial in range(6):
        U={(i,j,d):rng.choice(qs) for i,j,d in product(range(L),range(L),range(2))}
        def edge(i,j,d): return U[i%L,j%L,d]
        def face(i,j): return prod((edge(i,j,0),edge(i+1,j,1),conj(edge(i,j+1,0)),conj(edge(i,j,1))))
        A=prod(edge(i,0,0) for i in range(L)); B=prod(edge(0,j,1) for j in range(L))
        C=prod((A,B,conj(A),conj(B)))
        S=sum(dot(sub(face(i,j),one),sub(face(i,j),one)) for i,j in product(range(L),repeat=2))
        assert dot(sub(C,one),sub(C,one))<=L*L*S; count+=1
        old={(i,j):face(i,j) for i,j in product(range(L),repeat=2)}
        for j in range(L): U[L-1,j,0]=mul(minus,U[L-1,j,0])
        assert all(face(i,j)==old[i,j] for i,j in old); count+=1
        assert prod(edge(i,0,0) for i in range(L))==mul(minus,A); count+=1
print(f'PASS {count} exact rational controls (quaternion Gram, winding charge, plaquette seam and rectangle chord bound)')
# Source-gradient spectral mass at critical linear rate is insufficient.
# On diagonal eigenvalues 2^-k choose |B_k|^2=2^-k. Then total
# gradient energy stays below 1, cumulative mass <=2t, inverse cost=N.
for n in (1,4,16,64):
    lam=[F(1,2**k) for k in range(1,n+1)]
    assert sum(lam)<1; count+=1
    assert sum(v/v for v in lam)==n; count+=1
    for t in lam:
        assert sum(v for v in lam if v<=t)<=2*t; count+=1
    # A quadratic low-band budget has bounded inverse cost.
    assert sum(v*v/v for v in lam)<1; count+=1
print(f'PASS {count} total exact rational controls, including critical inverse obstruction')
