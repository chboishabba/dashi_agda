#!/usr/bin/env python3
"""Exact endpoint insertion checks for the CSK seam on finite transfers."""
import sympy as s
K=s.Matrix([[3,1],[1,2]])
O=s.diag(2,-1)
one=s.eye(2)
checks=0
def check(a,b):
    global checks
    assert a==b,(a,b)
    checks+=1

for n in range(1,8):
    # Differentiate exp(t O/2) K exp(t O/2) to order two,
    # then power by the noncommutative product rule.
    K1=(O*K+K*O)/2
    K2=(O**2*K+2*O*K*O+K*O**2)/4
    P,Q,R=one,s.zeros(2),s.zeros(2)
    for _ in range(n):
        P,Q,R=P*K,Q*K+P*K1,R*K+2*Q*K1+P*K2
    interior=sum((K**r*O*K**(n-r) for r in range(1,n)),s.zeros(2))
    check(Q,(O*P+P*O)/2+interior)
    Z=s.trace(P**2)
    Z1=2*s.trace(P*Q)
    Z2=2*s.trace(Q*Q+P*R)
    g=s.Matrix(2,2,lambda i,j:Q[i,j]/P[i,j])
    v=s.Matrix(2,2,lambda i,j:R[i,j]/P[i,j]-g[i,j]**2)
    def mean(f):
        return sum(P[i,j]**2*f(i,j) for i in range(2) for j in range(2))/Z
    mg=mean(lambda i,j:g[i,j])
    vg=mean(lambda i,j:(g[i,j]-mg)**2)
    check(Z1/Z,2*mg)
    check(Z2/Z-(Z1/Z)**2,2*mean(lambda i,j:v[i,j])+4*vg)
    # Centered seam scores annihilate constants.
    check(mean(lambda i,j:2*(g[i,j]-mg)),0)
print(f'{checks} exact insertion checks PASS')
