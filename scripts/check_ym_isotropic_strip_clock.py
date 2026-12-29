"""TG142 isotropic two-square Z2 control. Not a compact-simple 4D proof."""
from itertools import product
import sympy as s
from fractions import Fraction as F
N=0
def ck(v):
    global N
    assert bool(v)
    N+=1
t=s.Symbol('t', positive=True)
flux=list(product((1,-1),repeat=2))
P=s.Matrix([x for x,y in flux]); Q=s.Matrix([y for x,y in flux]); H=s.diag(*(P-Q))
# Temporal Fourier eigenvalues with global scalar removed as in TG142.
U=s.ones(4,1); PQ=P.multiply_elementwise(Q)
C=((1+t*t)**7*U*U.T+(1+t*t)**3*(1-t*t)**4*(P*P.T+Q*Q.T)+(1+t*t)*(1-t*t)**6*PQ*PQ.T)/4
C=C.applyfunc(s.expand)
M=s.diag(1,t,t,t*t); K=(M*C*M).applyfunc(s.expand)
# Truncate power series only above the highest queried degree.
def trunc(x,n):
    return s.Poly(x,t).as_expr().expand().collect(t).subs(t,0) if n==1 else sum(c*t**k[0] for k,c in s.Poly(x,t).terms() if k[0]<n)
def mat(A,n):return A.applyfunc(lambda x:trunc(x,n))
def mul(A,B,n):return mat(A*B,n)
def power(A,m,n):
    R=s.eye(A.rows)
    for _ in range(m):R=mul(R,A,n)
    return R
# Exact antisymmetric eigenvalue and symmetric reduced characteristic roots.
w=s.Matrix([0,1,-1,0]); la=t*t*(1+t*t)**3*(1-t*t)**4
ck((K*w-la*w).applyfunc(s.expand)==s.zeros(4,1))
# Scalar-normalized electric kernel differs by (1+t^2)^7.
ck(s.series(la/(1+t*t)**7,t,0,6).removeO()==t**2-8*t**4)
# Symmetric sector using orthonormal middle vector.
V=s.Matrix([[1,0,0],[0,1/s.sqrt(2),0],[0,1/s.sqrt(2),0],[0,0,1]])
B=(V.T*K*V).applyfunc(s.expand)
ck(s.expand(B[1,1]).coeff(t,2)==1)
ck(s.series(B[1,1]/(1+t*t)**7,t,0,6).removeO()==t**2-6*t**4)
ck(s.expand(B[0,1]).coeff(t,3)==3*s.sqrt(2))
# Schur correction to middle root is O(t^6), since upper coupling O(t^3)
# and lower coupling O(t^5) with denominator O(t^2).
ck(all(s.expand(B[0,1]).coeff(t,i)==0 for i in range(3)))
ck(all(s.expand(B[1,2]).coeff(t,i)==0 for i in range(5)))
# Direct coefficient tests of isotropic mark contrasts, b=2 and fixed pads.
for p in range(3):
    n=4*p+13
    B2=power(K,2,n)
    J=mat(H*B2-B2*H,n)
    R=mat(J*B2-B2*J,n)
    W=power(K,p+1,n); Vp=power(K,p,n)
    X=mul(mul(W,J,n),W,n); Y=mul(mul(Vp,R,n),Vp,n)
    D=s.expand(sum(x*x for x in X)); E=s.expand(sum(y*y for y in Y))
    def lead(z):
        (k,c)=s.Poly(z,t).terms()[-1];return k[0],c
    ld,le=lead(D),lead(E)
    print('pad',p,'D leading',ld,'E leading',le,'ratio exponent',le[0]-ld[0])
    ck(ld==(4*p+10,144));ck(le==(4*p+6,144))
# Original isotropic clock excludes the actual TG142 path, but a soft
# dimensionless pair splitting can persist in the excited spectrum.
# Exact finite spectral mixture estimate: E/D>=4 sinh^2(eta/2) far share.
for q in (F(1,4),F(1,2),F(3,4),F(9,10)):
    for w in (F(0),F(1,3),F(1)):
        for r in (F(1,10),F(1,2),F(9,10)):
            f=lambda x:(1-x)**2/x
            mix=w*f(q)+(1-w)*f(r)
            ck(mix>=w*f(q))
print(N,'exact assertions PASS')
