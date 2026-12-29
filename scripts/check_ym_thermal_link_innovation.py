"""TG120: exact two-energy conditional link innovation controls."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import sympy as s
N=0
def ck(x):
    global N
    assert bool(x)
    N+=1
# A reversible four-state transfer with noncommuting retained projection.
W=s.Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
P=s.kronecker_product(s.eye(2),s.ones(2,2)/2); Q=s.eye(4)-P
for seed in range(1,13):
    rot=s.eye(4); rot[1,1]=rot[3,3]=s.Rational(3,5); rot[1,3]=-s.Rational(4,5); rot[3,1]=s.Rational(4,5)
    U=W*rot
    lam=[s.Integer(1),s.Rational(seed+2,5*(seed+3)),s.Rational(1,seed+5),s.Rational(1,seed+8)]
    K=U*s.diag(*lam)*U.T
    rho=1-max(lam[1:])**2
    ck(K*s.ones(4,1)==s.ones(4,1)); ck(all(x>0 for x in K)); ck(P*K!=K*P)
    ck(U.T*U==s.eye(4)); ck(Q*P==s.zeros(4))
    # rho Q <= I-K² on the original full space, not compression.
    C=s.eye(4)-K*K-rho*Q
    for mask in range(1,16):
        ix=[k for k in range(4) if mask>>k&1]; ck(C.extract(ix,ix).det()>=0)
    h=s.Matrix([seed%5-2,3-seed%7,seed%3,1-seed%4]); h0=Q*h; H=max(abs(x) for x in h0)
    M=s.diag(*h0); m=U.T*M*U
    ck(P*M*P==s.zeros(4)); ck(m==m.T)
    for v in [s.Rational(1,3),s.Rational(2,3),s.Rational(9,10),s.Integer(1)]:
        for a in range(4):
            ids=[j for j in range(4) if lam[j]>=v*lam[a]]
            d=min(s.Integer(1),(1-(v*lam[a])**2)/rho)
            # Conditional-detail compression and bounded multiplication sandwich.
            E=U[:,ids]; q=E.T*Q*E
            for j in range(len(ids)):
                ck(q[j,j]<=d)
            ck(sum(m[a,j]**2 for j in ids)<=H**2*min(1,4*d))
        for b,l,r in [(2,0,0),(2,1,2),(4,2,0)]:
            i=l+b//2; j=r+b//2; T=i+j+b; Z=sum(x**(2*T) for x in lam)
            Dn=0; D=0
            for x,y in product(range(4),repeat=2):
                weight=lam[x]**(2*i)*lam[y]**(2*j)*(lam[x]**b-lam[y]**b)**2/Z
                D+=weight*m[x,y]**2
                if min(lam[x],lam[y])>=v*max(lam[x],lam[y]): Dn+=weight*m[x,y]**2
            thermal=sum(x**(2*T)*min(1,4*(1-(v*x)**2)/rho) for x in lam)/Z
            bd=2*H**2*(1-v**b)**2*thermal
            ck(Dn<=bd);ck(Dn<=D)
            for cut in [s.Rational(1,4),s.Rational(1,2)]:
                high=sum(x**(2*T) for x in lam if x<cut)/Z
                ck(thermal<=min(1,4*(1-(v*cut)**2)/rho)+high)
# Retained coherent slow mode: all local innovation control can coexist with vanishing ratio.
for n in (2,4,8,16,32,64):
    lam=1-s.Rational(1,n*n); b=2*n
    A=s.Matrix([[(1+lam)/2,(1-lam)/2],[(1-lam)/2,(1+lam)/2]])
    B=s.Matrix([[s.Rational(3,4),s.Rational(1,4)],[s.Rational(1,4),s.Rational(3,4)]])
    K=s.kronecker_product(A,B);h=s.Matrix([1,1,-1,-1]);rho=s.Rational(3,4)
    ck(Q*h==s.zeros(4,1));ck(P*K==K*P);ck(K*h==lam*h)
    C=s.eye(4)-K*K-rho*Q
    for mask in range(1,16):
        ix=[k for k in range(4) if mask>>k&1];ck(C.extract(ix,ix).det()>=0)
    R=(1-lam**b)**2/lam**b; ck(R<=s.Rational(16,n*n))
print(f'{N} exact rational assertions PASS')
raw=Path(__file__).read_bytes();print('git blob',hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest())
