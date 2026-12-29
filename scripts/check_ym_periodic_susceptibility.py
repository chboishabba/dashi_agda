"""Exact finite spectral and source-response diagnostics; no continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random

checks=0
def check(b):
    global checks
    assert b
    checks+=1

# Positive finite transfer: periodic connected one-slice covariance equals
# doubled-transfer difference mark. Center by the finite-period trace mean.
rng=Random(480)
for trial in range(120):
    L=rng.randrange(5,11)
    lam=[F(1),F(rng.randrange(1,6),7),F(rng.randrange(1,6),7)]
    B=[[F(0) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(i,3):B[i][j]=B[j][i]=F(rng.randrange(-4,5),3)
    Z=sum(x**L for x in lam);mean=sum(lam[i]**L*B[i][i] for i in range(3))/Z
    C=[[B[i][j]-(mean if i==j else 0) for j in range(3)] for i in range(3)]
    pairs=list(product(range(3),repeat=2));s=[lam[i]*lam[j] for i,j in pairs]
    D=[[B[i][k]*(j==l)-(i==k)*B[j][l] for k,l in pairs] for i,j in pairs]
    cov=[]
    for n in range(L):
        c=sum(lam[i]**(L-n)*lam[j]**n*C[i][j]**2 for i,j in product(range(3),repeat=2))/Z
        r=sum(s[i]**(L-n)*s[j]**n*D[i][j]**2 for i,j in product(range(9),repeat=2))/(2*Z**2)
        check(c==r);check(c>=0);cov.append(c)
    for n in range(1,L):check(cov[n]==cov[L-n])
    # Ratio band [1/2,2], reference r=1; finite window J=2.
    r=1;J=2
    band=sum(s[i]**(L-r)*s[j]**r*D[i][j]**2 for i,j in product(range(9),repeat=2) if F(1,2)<=s[j]/s[i]<=2)/(2*Z**2)
    check((J+1)*band<=2**J*sum(cov[r:r+J+1]))
    # Nonnegative cyclic covariance row bounds every signed temporal form.
    for _ in range(4):
        u=[F(rng.randrange(-3,4)) for i in range(L)]
        quad=sum(u[i]*u[j]*cov[(j-i)%L] for i,j in product(range(L),repeat=2))
        check(quad<=sum(x*x for x in u)*sum(cov))

# Finite coupling tilt x=exp(-b) with nonnegative integer V. The slope
# identity x d_x E[V]=Var(V) is exact for arbitrary positive polynomial weights.
for weights in product(range(1,5),repeat=3):
    for x in [F(1,8),F(1,3),F(1,2),F(3,4),F(1)]:
        z=sum(w*x**i for i,w in enumerate(weights))
        n=sum(i*w*x**i for i,w in enumerate(weights))
        n2=sum(i*i*w*x**i for i,w in enumerate(weights))
        dz=sum(i*w*x**(i-1) for i,w in enumerate(weights) if i)
        dn=sum(i*i*w*x**(i-1) for i,w in enumerate(weights) if i)
        check(x*(dn*z-n*dz)==n2*z-n*n)
        check(n2*z-n*n>=0)
# Narrow source-response peak: integrated derivative budget does not give
# a pointwise extensive susceptibility bound. Exact binary Gibbs moments.
for N in range(1,101):
    D=N*N;mean=F(D,2);var=F(D*D,4)
    check(var/mean==F(D,2))
    for x in (F(1,2),F(1,3)):
        later=D*x**D/(1+x**D)
        check(0<=mean-later<=mean)
print(f'{checks} exact assertions PASS')
