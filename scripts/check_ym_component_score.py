"""TG72: finite component score/mark cancellation, not a Wilson gap test."""
import itertools as it
import math
import sympy as S
import numpy as np
from scipy.special import ive

checks = 0
def check(ok):
    global checks
    assert ok
    checks += 1

# Exact rooted incidence of the original P.98 singleton and root-star graphs.
for n, edges in [(2, [(0, 1)]*6), (8, [(i,j) for i,j in it.combinations(range(8),2) if i//2 != j//2])]:
    B = S.Matrix([[int(i==k)-int(j==k) for k in range(1,n)] for i,j in edges])
    for seed in range(4):
        w = [S.Rational(5+(i+seed)%5, 7) for i in range(len(edges))]
        W = S.diag(*w)
        H = B.T*W*B
        inv = H.inv()
        R = B*inv*B.T
        check(S.trace(W*R)==n-1)
        P = S.eye(len(edges))-B*inv*B.T*W
        check(P*P==P)
        check(B.T*W*P==S.zeros(n-1,len(edges)))
        check(P.T*W==W*P)
        # Aligned source mark from the exact flat determinant derivative.
        for e in range(len(edges)):
            b=B[e,:]
            t=S.symbols('t')
            # rank-one determinant lemma, directly on the root-fixed H.
            check(S.expand((H+t*b.T*b).det(method='domain-ge')/H.det()-1-t*R[e,e])==0)

# Gaussian scaling: a homogeneous Taylor term of degree 2k gains beta^-k;
# inserting d/2-beta|y|^2/2 multiplies the moment by -k.
for d in (3, 7, 21, 56):
    for k in range(8):
        mom=S.rf(S.Rational(d,2),k)
        check(S.Rational(d,2)*mom-S.rf(S.Rational(d,2),k+1)==-k*mom)

# Actual weighted singleton SU2: three opposite pairs of staples in S^3.
# Use stable ratios and centered flat references, then compare the beta tangent.
def m(t): return ive(2,t)/ive(1,t)
def s(t):
    a=m(t)
    return t*(1-a*a)-2*a
for beta in (4.,8.,16.,32.,64.,128.):
    for angle in (.03,.08,.16):
        for tilt in (0.,.1,-.1):
            w=np.array([1+tilt,1,1,1,1,1])
            u=np.array([[math.cos(angle),math.sin(angle),0,0],[math.cos(angle),-math.sin(angle),0,0], [math.cos(angle),0,math.sin(angle),0],[math.cos(angle),0,-math.sin(angle),0],[1,0,0,0],[1,0,0,0]])
            v=w@u; r=np.linalg.norm(v); T=w.sum(); alpha=u@v/r
            classic=beta*(1-alpha)
            mark=beta*(m(beta*T)-m(beta*r)*alpha)
            tangent=beta*(s(beta*T)-s(beta*r)*alpha)
            def marks(b): return b*(m(b*T)-m(b*r)*alpha)
            h=1e-4
            numerical=(marks(beta*math.exp(h))-marks(beta*math.exp(-h)))/(2*h)
            check(np.max(abs(tangent-numerical))<2e-7)
            check(np.max(abs(mark-classic))<2*(T-r+max(1-alpha)))
            check(np.max(abs(tangent-classic))<2*(T-r+max(1-alpha))/beta)
            # Actual total weighted score is the sum of the marked tangents/marks.
            check(abs(w@mark-beta*(T*m(beta*T)-r*m(beta*r)))<1e-10)
            check(abs(w@tangent-beta*(T*s(beta*T)-r*s(beta*r)))<1e-10)

# Complete conditional marked quotient: exact finite exterior fixture.
# A change of every mark by its own Q/eps cannot be discarded as a common scale.
from fractions import Fraction as F
for k in range(1,30):
    p=[F(1,3),F(2,3)]; A=[F(k,5),F(2,7)]
    U=[[F(k,4),F(2,3)],[F(1,5),F(-1,2)]]
    V=[[F(1),F(2)],[F(2),F(1)]]
    Q=[[F(1,9),F(-1,7)],[F(1,8),F(2,9)]]
    ep=[[F(1,40),F(-1,30)],[F(1,50),F(1,60)]]
    mean=lambda z:sum(pi*zi for pi,zi in zip(p,z))
    uu=[a*b for a,b in U]; vv=[a*b for a,b in V]
    D=mean(vv); R=mean(uu)/D; phi=[a-R*b for a,b in zip(uu,vv)]
    du=[(a-q+e)*b+a*(b-r+f) for (a,b),(q,r),(e,f) in zip(U,Q,ep)]
    qterm=[q*b+r*a for (a,b),(q,r) in zip(U,Q)]
    eterm=[e*b+f*a for (a,b),(e,f) in zip(U,ep)]
    dotE=mean(du)-mean([a*b for a,b in zip(uu,A)])+mean(uu)*mean(A)
    dotD=2*D-mean([a*b for a,b in zip(vv,A)])+D*mean(A)
    check(mean(phi)==0)
    check(dotE-R*dotD==-mean(qterm)+mean(eterm)-mean([a*b for a,b in zip(phi,A)]))

# All regular/rough power budgets use only L>=1, delta^2<=L/beta.
for r in range(13):
    for beta in (1.,2.,4.,16.,256.):
        for L in (1.,2.,16.,256.):
            delta=min(.5,math.sqrt(L/beta)); g=beta**-.5
            check(beta*g**r*delta**max(6-r,0)<=beta**-2*L**3+1e-12)
            check(beta**-1*g**r*delta**max(2-r,0)<=beta**-2*L+1e-12)
            if L>=beta:
                check(L**(r/2+2)<=beta**-2*L**(r/2+4)+1e-12)
print(f'{checks} controls PASS')
