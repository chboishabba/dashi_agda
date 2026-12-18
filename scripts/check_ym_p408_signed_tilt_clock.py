"""Exact finite normalized-tilt and physical-clock budget controls.
Not a continuous Wilson calculation or a mass-gap certificate.
"""
from fractions import Fraction as Q
from itertools import product

checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def E(p, x):
    return sum(a*b for a,b in zip(p,x))

def center(p,x):
    m=E(p,x)
    return [v-m for v in x]

def mul(x,y):
    return [a*b for a,b in zip(x,y)]

def cov(p,x,y):
    return E(p,mul(center(p,x),center(p,y)))

# Correlated four-state original law, arbitrary signed marks and positive tilt.
# Test signed subtraction BEFORE taking norms and exact centered covariance split.
for weights in product((1,2,5), repeat=4):
    p=[Q(w,sum(weights)) for w in weights]
    for R in ((1,2,3,4),(2,1,5,3),(1,1,1,1),(7,2,1,4)):
        z=E(p,R); r=[v/z for v in R]; pp=mul(p,r)
        e=[v-1 for v in r]; delta2=E(p,mul(e,e))
        check(E(p,e)==0)
        check(delta2==E(p,mul(r,r))-1)
        check(delta2*z*z<=E(p,[(v-1)**2 for v in R]))
        for F,G,H in (((1,-2,3,-4),(4,3,-1,2),(1,5,2,-4)),((0,1,1,0),(2,-2,3,-3),(-1,4,0,2)),((1,1,1,1),(0,1,2,3),(2,3,4,5))):
            D=[a-b for a,b in zip(G,H)]; f=center(p,F); d=center(p,D)
            main=E(p,mul(e,mul(f,d))); cf=E(p,mul(e,f)); cd=E(p,mul(e,d))
            diff=cov(pp,F,D)-cov(p,F,D)
            check(diff==main-cf*cd)
            check(diff==cov(pp,F,G)-cov(pp,F,H)-cov(p,F,G)+cov(p,F,H))
            check(main*main<=delta2*E(p,mul(mul(f,d),mul(f,d))))
            check(cf*cf<=delta2*E(p,mul(f,f)))
            check(cd*cd<=delta2*E(p,mul(d,d)))
            check(E(p,mul(mul(f,d),mul(f,d)))**2<=E(p,[v**4 for v in f])*E(p,[v**4 for v in d]))

# Minkowski product-expansion majorant: exact L2 squared for arbitrary
# correlated joint factors, no independent normalizers.
for weights in ((1,2,3,4),(4,1,2,3),(1,1,1,1)):
    p=[Q(w,sum(weights)) for w in weights]
    for N in range(1,7):
        z=Q(1,8); factors=[[1+z*Q((i+2*j)%3-1) for i in range(4)] for j in range(N)]
        R=[Q(1)]*4
        for f in factors:R=mul(R,f)
        D=(1+z)**N-1
        check(E(p,[(v-1)**2 for v in R])<=D*D)
        Z=E(p,R)
        check(E(p,[(v/Z-1)**2 for v in R])<=D*D/(Z*Z))

# Existing dyadic Schur recurrence, explicitly normalize by physical clock.
# j counts levels from coarse to fine; ell_j in coarse dimensionless units.
for theta in (Q(1,4),Q(1,2),Q(17,32),Q(3,4)):
    for N in range(1,31):
        a=Q(3,7); M=Q(5,2); L=Q(1,100)
        gap=a*M; physical_loss=Q(0)
        for j in range(N):
            ell=L*theta**j
            physical_loss+=ell/a
            gap=(gap-ell)/2; a/=2
        check(gap/a==M-physical_loss)
        check(physical_loss==L/Q(3,7)*sum((2*theta)**j for j in range(N)))
        if theta==Q(1,4):check(physical_loss<=2*L/Q(3,7))
        if theta==Q(1,2):check(physical_loss==N*L/Q(3,7))
        if theta==Q(17,32):check(physical_loss==16*L/Q(3,7)*((Q(17,16))**N-1))
        # If ell is already physically normalized (or includes a_j), no doubling.
        a=Q(3,7);gap=a*M
        for j in range(N):
            gap=(gap-a*L*theta**j)/2;a/=2
        check(gap/a==M-L*sum(theta**j for j in range(N)))
        check(gap/a>=M-L/(1-theta))
print(f'{checks} exact assertions PASS')
