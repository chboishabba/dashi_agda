"""TG155: exact finite marked-edge thermal folds, not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

def tr(a): return sum(a[i][i] for i in range(len(a)))
def transpose(a): return tuple(zip(*a))
def mul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)
def power(a,k):
    o=tuple(tuple(F(i==j) for j in range(len(a))) for i in range(len(a)))
    while k:
        if k&1: o=mul(o,a)
        k//=2
        if k: a=mul(a,a)
    return o

def diag(d): return tuple(tuple(v if i==j else F(0) for j in range(len(d))) for i,v in enumerate(d))
def prod(*args):
    a=args[0]
    for b in args[1:]: a=mul(a,b)
    return a

rng=Random(155)
# Real orthogonal Walsh basis; positive, symmetric transfer in configuration space.
U=tuple(tuple(F((-1)**((i&j).bit_count()),2) for j in range(4)) for i in range(4))
check(mul(U,transpose(U))==diag((1,)*4))
for case in range(16):
    lam=(F(1),F(2+case%2,10),F(1,5+case%3),F(1,8+case%4))
    K=prod(U,diag(lam),transpose(U))
    check(all(x>0 for row in K for x in row))
    check(all(sum(row)==1 for row in K))
    # Signed non-symmetric local row mark. The other orientation is its transpose.
    G=tuple(tuple(F(rng.randint(-5,5),3) for j in range(4)) for i in range(4))
    A=tuple(tuple(K[i][j]*G[i][j] for j in range(4)) for i in range(4))
    At=transpose(A)
    Ae=prod(transpose(U),A,U)
    for L in (4,6,8,12):
        N=2*L; Z=sum(x**N for x in lam)
        for n in (2,4,8):
            if N<2*n: continue
            # All exponents used in the fold are integral here, except v; take only admitted integral v for tests.
            if N%n: continue
            v=N//n-2
            Mmark=tuple(tuple(K[i][j]*abs(G[i][j])**(2*n) for j in range(4)) for i in range(4))
            moment=tr(mul(Mmark,power(K,N-1)))/Z
            # Full original periodic 2n-row product after folding, including overlapping/adjacent rows.
            for orient in (A,At):
                B=mul(orient,transpose(orient)); Be=prod(transpose(U),B,U)
                folded=tr(mul(power(B,n),power(K,N-2*n)))/Z
                R=tr(power(mul(B,power(K,v)),n))/Z
                check(0<=R<=folded<=moment)
                for q in range(5):
                    # High-energy sets can be arbitrary spectral projections for the Hölder estimate.
                    J=tuple(range(q,4))
                    w=sum(lam[i]**N for i in J)/Z
                    C=sum(lam[i]**(N-2)*Be[i][i] for i in J)/Z
                    check(C>=0)
                    check(C**n<=w**(n-1)*R)
                    check(C**n<=w**(n-1)*moment)
            # Actual near-static/high-high cut: arbitrary subsets of ordered entries are allowed.
            for cut in sorted(set(lam+(F(0),))):
                J=tuple(i for i in range(4) if lam[i]<=cut)
                w=sum(lam[i]**N for i in J)/Z
                # Each ordered contribution bounded by its own long-arc trace.
                C1=sum(lam[i]**(N-2)*sum(abs(z)**2 for z in Ae[i]) for i in J)/Z
                C2=sum(lam[i]**(N-2)*sum(abs(Ae[j][i])**2 for j in range(4)) for i in J)/Z
                check(C1**n<=w**(n-1)*moment and C2**n<=w**(n-1)*moment)
                for l in range(1,L-2):
                    r=L-2-l
                    for ratio in (F(0),F(1,2),F(4,5),F(1)):
                        # lambda_min/lambda_max >= ratio is the relative energy band.
                        pairs=[(i,j) for i,j in product(J,repeat=2) if min(lam[i],lam[j])>=ratio*max(lam[i],lam[j])]
                        val=sum(lam[i]**(2*(l+1))*lam[j]**(2*r)*abs(Ae[i][j])**2 for i,j in pairs)/Z
                        a=sum(lam[i]**(2*(l+1))*lam[j]**(2*r)*abs(Ae[i][j])**2 for i,j in pairs if lam[i]>=lam[j])/Z
                        b=val-a
                        check(a<=C1 and b<=C2)
                        check(val**n<=2**n*w**(n-1)*moment)

# Unweighted occupation does not bound RO7's four-power shifted tail.
for N in (8,12,20):
    for m in range(2,20):
        lam=F(1,m); multiplicity=m**(N-4)
        Z=1+multiplicity*lam**N
        w=multiplicity*lam**N/Z
        shifted=multiplicity*lam**(N-4)/Z
        check(shifted==1/Z and shifted>F(1,2) and w<=lam**4)
print(f'{checks} exact rational assertions PASS')
