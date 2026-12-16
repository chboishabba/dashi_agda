#!/usr/bin/env python3
"""Exact finite controls for GB3 parity and visibility (not Wilson gap tests)."""

from fractions import Fraction as F
from itertools import product


checks = 0


def check(value):
    global checks
    assert value
    checks += 1


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def norm2(vector):
    return dot(vector, vector)


def scale(value, vector):
    return tuple(value * entry for entry in vector)


def add(left, right):
    return tuple(a + b for a, b in zip(left, right))


def projection(direction, vector):
    return scale(dot(direction, vector) / norm2(direction), direction)


# Two-state positive symmetric transfer.
for rho, b in product((F(1, 2), F(3, 4), F(9, 10), F(99, 100), F(999, 1000)), range(1, 9)):
    t = rho**b
    X = (F(1), F(-1))
    D = norm2(X)
    S = lambda v: scale(1 + t, v)
    A = lambda v: ((1 - t) * v[0], -(1 - t) * v[1])
    theta = lambda v: (v[1], v[0])
    z = A(X)
    check(theta(X) == scale(-1, X)); check(theta(z) == z)
    check(S(z) == scale(1 - t * t, (F(1), F(1))))
    check(norm2(S(z)) > 0); check(dot(X, A(z)) == (1 - t) ** 2 * D)
    check(dot(X, A(z)) ** 2 == ((1 - t) / (1 + t)) ** 2 * D * norm2(S(z)))
    E = D * (1 - t) ** 2 / t; Q = ((1 - t) / (1 + t)) ** 2
    check(E / D == 4 * Q / (1 - Q)); check(dot(X, S(z)) == 0)

# Signed numerator control.
x = (F(3), F(1))
direction = (F(3), F(-1))
D = norm2(x)
projected = projection(direction, x)
complement = add(x, scale(-1, projected))
check(dot(x, projected) == F(32, 5))
check(dot(x, projected) > D / 2)
check(dot(x, add(projected, complement)) == D)
A2x = (x[0] / 64, 9 * x[1] / 16)
check(dot(A2x, projected) == -F(27, 80))
check(dot(A2x, projected) < 0)

# Strictly positive symmetric stochastic 3x3 transfer with the same contrasts.
u = (F(1), F(1), F(1))
v = (F(1), F(1), F(-2))
w = (F(1), F(-1), F(0))
K = [
    [u[i] * u[j] / 3 + F(7, 8) * v[i] * v[j] / 6 + F(1, 4) * w[i] * w[j] / 2 for j in range(3)]
    for i in range(3)
]
for i in range(3):
    check(sum(K[i]) == 1)
    for j in range(3):
        check(K[i][j] > 0 and K[i][j] == K[j][i])
for vector, eigenvalue in ((u, F(1)), (v, F(7, 8)), (w, F(1, 4))):
    check(tuple(dot(row, vector) for row in K) == scale(eigenvalue, vector))

print(checks, "exact rational assertions PASS")
from fractions import Fraction as F
from itertools import product
N=0
def ck(v):
    global N
    assert v
    N+=1
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def norm2(x): return dot(x,x)
def scale(a,x): return tuple(a*b for b in x)
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def proj(w,x): return scale(dot(w,x)/norm2(w),w)
# Two-state positive symmetric transfer eigenvalues 1,rho.
# In off-diagonal pair coordinates, reflection exchanges ij and ji.
for rho,b in product((F(1,2),F(3,4),F(9,10),F(99,100),F(999,1000)),range(1,9)):
    t=rho**b; X=(F(1),F(-1)); D=norm2(X)
    S=lambda v:scale(1+t,v)
    A=lambda v:((1-t)*v[0],-(1-t)*v[1])
    theta=lambda v:(v[1],v[0])
    z=A(X); az=A(z); sz=S(z)
    ck(theta(X)==scale(-1,X)); ck(theta(z)==z)
    ck(sz==scale(1-t*t,(F(1),F(1))))
    ck(norm2(sz)>0); ck(dot(X,az)==(1-t)**2*D)
    ck(dot(X,az)**2==((1-t)/(1+t))**2*D*norm2(sz))
    E=D*(1-t)**2/t; Q=((1-t)/(1+t))**2
    ck(E/D==4*Q/(1-Q)); ck(dot(X,sz)==0)
# Two skew pair directions with contrast magnitudes 1/8,3/4.
# Use an orthonormal skew basis; the common sqrt(2) cancels.
X=(F(3),F(1)); w=(F(3),F(-1)); D=norm2(X)
BX=proj(w,X); B0X=add(X,scale(-1,BX))
ck(dot(X,BX)==F(32,5)); ck(dot(X,BX)>D/2)
ck(dot(X,add(BX,B0X))==D)
A2X=(X[0]/64,9*X[1]/16)
ck(dot(A2X,BX)==-F(27,80)); ck(dot(A2X,BX)<0)
# Strictly positive symmetric stochastic 3x3 K with these contrasts.
u=(F(1),F(1),F(1)); v=(F(1),F(1),F(-2)); w2=(F(1),F(-1),F(0))
K=[[u[i]*u[j]/3+F(7,8)*v[i]*v[j]/6+F(1,4)*w2[i]*w2[j]/2 for j in range(3)] for i in range(3)]
for i in range(3):
    ck(sum(K[i])==1)
    for j in range(3): ck(K[i][j]>0 and K[i][j]==K[j][i])
for vec,lam in ((u,F(1)),(v,F(7,8)),(w2,F(1,4))):
    ck(tuple(dot(row,vec) for row in K)==scale(lam,vec))
# Reflection parity gives a vanishing diagonal pairing, not a zero vector.
# A same-family OPE join is a logical adapter, not a new analytic estimate.
print(N,'exact rational assertions PASS')
