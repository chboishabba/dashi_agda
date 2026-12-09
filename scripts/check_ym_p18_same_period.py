"""Exact finite spectral controls; not a continuous Wilson calculation."""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(18)
checks = 0

def check(x):
    global checks
    assert x
    checks += 1

for eigen in [(Q(1), Q(3,4), Q(1,4)), (Q(1), Q(1), Q(1,2)), (Q(1), Q(99,100), Q(2,3))]:
    states = list(product(range(len(eigen)), repeat=2))
    lam = [eigen[i]*eigen[j] for i,j in states]
    f, M = 2, 10
    Z = sum(x**(2*f+M) for x in eigen)
    eta = Q(4,5)
    for _ in range(16):
        A = [[Q(rng.randint(-3,3)) for j in eigen] for i in eigen]
        B = [[Q(rng.randint(-3,3)) for j in eigen] for i in eigen]
        def double(C):
            return [[C[i][k]*(eigen[j]**f if j==l else 0) - (eigen[i]**f if i==k else 0)*C[j][l] for k,l in states] for i,j in states]
        D, E = double(A), double(B)
        def w(i,j,r): return lam[i]**(M-r)*lam[j]**r/(2*Z*Z)
        def self_pair(D,r): return sum(D[i][j]**2*w(i,j,r) for i,j in product(range(len(lam)), repeat=2))
        def reflected(C,r):
            return (sum(C[i][j]**2*eigen[i]**(M-r)*eigen[j]**r for i,j in product(range(len(eigen)),repeat=2))/Z - (sum(C[i][i]*eigen[i]**(f+M) for i in range(len(eigen)))/Z)**2)
        for r in range(1,M):
            check(self_pair(D,r)==reflected(A,r))
            check(self_pair(E,r)==reflected(B,r))
            hard1=hard2=near=Q(0)
            for i,j in product(range(len(lam)),repeat=2):
                ratio=lam[j]/lam[i]
                val=abs(D[i][j]*E[i][j])*w(i,j,r)
                if ratio<=eta: hard1+=val
                elif ratio>=1/eta: hard2+=val
                else: near+=val
                if ratio<=eta: check(w(i,j,r)<=eta**(r-1)*w(i,j,1))
                elif ratio>=1/eta: check(w(i,j,r)<=eta**(M-1-r)*w(i,j,M-1))
            check(hard1**2<=eta**(2*(r-1))*self_pair(D,1)*self_pair(E,1))
            check(hard2**2<=eta**(2*(M-1-r))*self_pair(D,M-1)*self_pair(E,M-1))
            check((hard1+hard2+near)**2<=self_pair(D,r)*self_pair(E,r))
            if r+1<M:
                decrement=sum(D[i][j]**2*w(i,j,r)*(1-lam[j]/lam[i]) for i,j in product(range(len(lam)),repeat=2))
                check(decrement==self_pair(D,r)-self_pair(D,r+1))
                near_dec=sum(abs(D[i][j]*E[i][j])*w(i,j,r)*abs(1-lam[j]/lam[i]) for i,j in product(range(len(lam)),repeat=2) if eta<lam[j]/lam[i]<1/eta)
                check(near_dec<=(1/eta-1)*near)
        # At fixed reference r=1, moments of x=lambda_j/lambda_i
        # are exactly same-period translated reflected covariance values.
        for n in range(M-2):
            check(sum(D[i][j]**2*w(i,j,1)*(lam[j]/lam[i])**n for i,j in product(range(len(lam)),repeat=2))==self_pair(D,1+n))
print(f'{checks} exact finite assertions PASS')
