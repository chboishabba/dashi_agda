"""Finite exact checks: shared-half spectral insertion and capped count hull.
Not continuous Wilson integration or a universal SAT acquisition bound.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from random import Random

rng = Random(53)
X = list(product((-1, 1), repeat=2))
H = [[F(1,2)*x[0]**(m&1)*x[1]**((m>>1)&1) for x in X] for m in range(4)]

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def trprod(A,B): return sum(A[i][j]*B[j][i] for i,j in product(range(4),repeat=2))
def matmul(A,B): return [[sum(A[i][k]*B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

checks = 0
for _ in range(128):
    lam = [F(1)]+[F(rng.randrange(1,9),32) for _ in range(3)]
    l = rng.randrange(1,4)
    def power(k): return [[sum(lam[m]**k*H[m][i]*H[m][j] for m in range(4)) for j in range(4)] for i in range(4)]
    K = power(l); R = power(3*l)
    Z = sum(t**(2*l) for t in lam); Z2 = sum(t**(4*l) for t in lam)
    # Actual shared-half insertion, with an arbitrary bounded signed endpoint observable.
    # This also models its conditional mean after integrating internal variables.
    E = [[F(rng.randrange(-12,13),7) for j in range(4)] for i in range(4)]
    A = [[K[i][j]*E[i][j] for j in range(4)] for i in range(4)]
    mu = [[K[i][j]**2/Z for j in range(4)] for i in range(4)]
    nu = [[K[i][j]*R[j][i]/Z2 for j in range(4)] for i in range(4)]
    p = [t**(2*l)/Z for t in lam]; s2 = sum(t*t for t in p)
    e = [dot(h,[dot(row,h) for row in A])/t**l for h,t in zip(H,lam)]
    a = [t*t/s2-t for t in p]
    short = trprod(A,K)/Z; long = trprod(A,R)/Z2
    assert sum(map(sum,mu))==sum(map(sum,nu))==1
    assert short==dot(p,e)
    assert long==dot([t*t/s2 for t in p],e)
    assert long-short==dot(a,e)
    assert p[0]>s2>F(1,2) and all(t<0 for t in a[1:])
    assert long-short==sum(-a[i]*(e[0]-e[i]) for i in range(1,4))
    # Rational equivalent of a0 <= 1-sqrt(s2).
    assert 1-a[0]>=0 and (1-a[0])**2>=s2
    var = sum(mu[i][j]*(E[i][j]-short)**2 for i,j in product(range(4),repeat=2))
    ev = sum(t*(v-short)**2 for t,v in zip(p,e))
    assert ev<=var
    chi = sum(t**3 for t in p)/s2**2-1
    assert (long-short)**2<=chi*ev
    assert chi==sum((nu[i][j]-mu[i][j])**2/mu[i][j] for i,j in product(range(4),repeat=2))
    checks+=10
print('shared-half spectral assertions:',checks)

# Unit-weight nonnegative binary counts. A fixed count j on the designated
# child gives an exact total-mass interval for a single relaxed contrast box.
def slice_mass(lo,hi,d,j):
    a,b=d,1-d
    L=max(j,ceil(3*j-hi[a]),ceil((lo[b]+3*j)/2),ceil(-hi[2]))
    U=min(floor(3*j-lo[a]),floor((hi[b]+3*j)/2),floor(-lo[2]))
    return (L,U) if L<=U else None

def hull_merge(A,B):
    out=[]
    for j in range(len(A)):
        pairs=[(A[i][0]+B[j-i][0],A[i][1]+B[j-i][1]) for i in range(j+1) if A[i] is not None and B[j-i] is not None]
        out.append((min(x[0] for x in pairs),max(x[1] for x in pairs)) if pairs else None)
    return out

def box():
    a,b=rng.randrange(4),rng.randrange(4)
    c=(2*a-b,2*b-a,-a-b)
    lo=tuple(F(x)-F(rng.randrange(7),rng.randrange(1,4)) for x in c)
    hi=tuple(F(x)+F(rng.randrange(7),rng.randrange(1,4)) for x in c)
    return lo,hi

def members(lo,hi):
    return {(a,b) for a,b in product(range(max(0,floor(-lo[2]))+1),repeat=2) if all(l<=x<=u for l,x,u in zip(lo,(2*a-b,2*b-a,-a-b),hi))}

def extent(S,d,j):
    M={sum(x) for x in S if x[d]==j}
    return ((min(M),max(M)) if M else None),M

checks=0; gaps=0; gains=0
for _ in range(384):
    boxes=[box() for _ in range(rng.randrange(2,5))]
    sets=[members(*b) for b in boxes]
    S={(0,0)}
    for T in sets: S={(a+c,b+d) for a,b in S for c,d in T}
    for d in (0,1):
        tables=[[slice_mass(*b,d,j) for j in range(4)] for b in boxes]
        for T,table in zip(sets,tables):
            for j,h in enumerate(table):
                exact,M=extent(T,d,j); assert h==exact
                assert not M or M==set(range(h[0],h[1]+1)); checks+=2
        t=[(0,0),None,None,None]
        for table in tables:t=hull_merge(t,table)
        for j,h in enumerate(t):
            exact,M=extent(S,d,j); assert h==exact; checks+=1
            if M and len(M)!=h[1]-h[0]+1:gaps+=1
        left=tables[0]
        right=[(0,0),None,None,None]
        for table in tables[1:]:right=hull_merge(right,table)
        assert hull_merge(left,right)==t; checks+=1
        # Sound lower-bound query after an inherited parent mass restriction.
        mlo=rng.randrange(1,8); mhi=mlo+rng.randrange(5)
        viable=[j for j,h in enumerate(t) if h is not None and max(mlo,h[0])<=min(mhi,h[1])]
        lower=min(viable,default=4)
        actual=[x[d] for x in S if mlo<=sum(x)<=mhi]
        assert not actual or min(actual)>=lower; checks+=1
        if actual and lower>=2:gains+=1
print('binary capped-hull assertions:',checks,'noninterval slice diagnostics:',gaps,'lower>=2 controls:',gains)
