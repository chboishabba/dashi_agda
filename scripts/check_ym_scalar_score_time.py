"""Exact finite controls for the periodic scalar-score susceptibility bound.
Not continuous Wilson integration or a physical mass-gap certificate.
"""
from fractions import Fraction as Q
from math import comb
from itertools import product
import sympy as S

checks = 0

def check(p):
    global checks
    assert p
    checks += 1

# A positive, symmetric finite transfer with a fixed scalar multiplication
# observable, K(t)=diag(t^A/2) C diag(t^A/2), s=log(t).
# Exact finite path enumeration tests both the pressure and temporal folds.
def pressure():
    C=S.Matrix([[3,1],[1,2]])
    A=S.diag(0,-2)
    for t,L in product((Q(1),Q(3,2),Q(2)),(6,8,10)):
        D=S.diag(1,1/t); K=D*C*D
        P=[S.eye(2)]
        for _ in range(L): P.append(P[-1]*K)
        Z=S.trace(P[L]); mean=S.trace(A*P[L])/Z
        cov=[S.trace(A*P[l]*A*P[L-l])/Z-mean**2 for l in range(L)]
        weights=[]
        for x in product(range(2),repeat=L):
            w=S.prod(K[x[i],x[(i+1)%L]] for i in range(L))
            weights.append((w,-2*sum(x)))
        check(sum(w for w,a in weights)==Z)
        total=sum(w*a for w,a in weights)/Z
        var=sum(w*(a-total)**2 for w,a in weights)/Z
        check(total==L*mean)
        check(var==L*sum(cov))
        check(all(c>=0 for c in cov))
        check(all(cov[l]>=cov[l+1] for l in range(L//2)))
        for r in range(L//2): check((2*r+1)*cov[r]<=sum(cov))
        # d_s E A = Var(A), with full periodic normalization.
        Kp=(A*K+K*A)/2
        Pp=sum((P[j]*Kp*P[L-1-j] for j in range(L)),S.zeros(2))
        deriv=L*(S.trace(A*Pp)*Z-S.trace(A*P[L])*S.trace(Pp))/Z**2
        check(deriv==var)


def folded():
    for L in (16,24,40):
        for y in (Q(0),Q(1,10),Q(1,2),Q(9,10),Q(99,100)):
            C=lambda l: y**l+y**(L-l)+Q(3,7)
            for k in range(1,5):
                for l in range(k+1,L-k):
                    d=min(l,L-l)-k; r=d//2; m=d-r
                    val=sum((-1)**(i+j)*comb(k,i)*comb(k,j)*C(l+j-i)
                            for i,j in product(range(k+1),repeat=2))
                    exact=(1-y)**(2*k)*(y**(l-k)+y**(L-l-k))
                    check((-1)**k*val==exact)
                    cap=Q(2*k,m+2*k)**(2*k)
                    check(exact<=2*cap*C(r))
                    check((2*r+1)*C(r)<=sum(C(j) for j in range(L)))
                    check(exact<=2*cap*sum(C(j) for j in range(L))/d)

if __name__=='__main__':
    pressure(); folded(); print('PASS',checks,'exact finite controls')
