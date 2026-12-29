"""TG167: exact polar increment Gram; scalar SU(2) jet and shift controls.
Finite matrices and numerical Bessel ratios are diagnostics, not a Wilson gap.
"""
import itertools as it
from fractions import Fraction as Q
import sympy as s
from scipy.special import ive

exact = numerical = 0
def ck(v):
    global exact
    assert v
    exact += 1

def nc(v):
    global numerical
    assert v
    numerical += 1

# Product electric spectrum, commuting magnetic multiplications, actual period.
I=s.eye(2); X=s.Matrix([[0,1],[1,0]])
def tensor(xs): return s.kronecker_product(*xs)
def flip(support): return tensor([X if i in support else I for i in range(3)])
O=[s.eye(8)-flip(S)/2 for S in [(0,), (0,1), (2,), (1,2)]]
for k in range(1,9):
    roots=[s.diag(1,s.Rational(k+i,k+i+2)) for i in range(3)]
    Croot=tensor(roots); C=Croot*Croot; inv=Croot.inv()
    M=s.eye(8)+sum((o for o in O),s.zeros(8))/s.Integer(12+k)
    K=M*C*M
    T=[Croot*o*inv for o in O]; A=[t-t.T for t in T]
    for N in (2,3,5):
        Z=s.trace(K**N); rho=K**N/Z
        W=Croot*M*K**(N-1)*M*Croot/Z
        ck(s.trace(W)==1)
        G=s.zeros(4); J=s.zeros(4); D=s.zeros(4)
        for i,j in it.product(range(4),repeat=2):
            G[i,j]=s.trace(W*(A[i].T*A[j]+A[j].T*A[i]))/2
            J[i,j]=s.trace(W*(T[i]*T[j].T-T[j].T*T[i]+T[j]*T[i].T-T[i].T*T[j]))/4
            D[i,j]=s.trace(rho*O[i]*O[j])-s.trace(K**(N-1)*(O[i]*K*O[j]+O[j]*K*O[i]))/(2*Z)
            ck(D[i,j]+G[i,j]/2==J[i,j])
            if not set([(0,), (0,1), (2,), (1,2)][i]) & set([(0,), (0,1), (2,), (1,2)][j]):
                ck(T[i]*T[j].T==T[j].T*T[i]); ck(J[i,j]==0)
        for c in it.product((-1,0,1),repeat=4):
            v=s.Matrix(c); ck((v.T*D*v)[0]>=0); ck((v.T*G*v)[0]>=0); ck((v.T*J*v)[0]>=0)
            ck((v.T*D*v)[0]<=sum(abs(J[i,j])*abs(c[i]*c[j]) for i,j in it.product(range(4),repeat=2)))
        for i in range(4): ck(s.trace(W*T[i].T*T[i])<=s.trace(rho*O[i]**2))

# Negative controls: the locality and commuting-magnetic hypotheses matter.
Croot=s.diag(1,s.Rational(2,3),s.Rational(3,4),s.Rational(1,3))
O1=tensor([X,I]); O2=tensor([I,X]); inv=Croot.inv()
T1=Croot*O1*inv; T2=Croot*O2*inv
ck(T1*T2.T!=T2.T*T1)  # nonproduct electric spectrum
Croot=s.diag(1,s.Rational(2,3)); C=Croot*Croot
M=s.diag(1,s.Rational(1,2)); H=X; K=M*C*M
Z=s.trace(K**3); W=Croot*M*K**2*M*Croot/Z
T=Croot*H*Croot.inv(); A=T-T.T
D=s.trace(K**3*H**2-K**2*H*K*H)/Z
ck(D+s.trace(W*A.T*A)/2!=s.trace(W*(T*T.T-T.T*T))/2)

# Polynomial electric kernel jets: y=1-t^2, degree p-q <= k.
b,t,y=s.symbols('b t y'); der=lambda f:s.diff(f,t)-2*t*s.diff(f,y)
f=s.Integer(1); g=s.Integer(1)
for k in range(1,9):
    f=s.expand(-y*der(der(f))+(3*t-2*b*y)*der(f)+(3*b*t-b*b*y)*f)
    g=s.expand(-(1-t*t)*s.diff(g,t,2)+(3*t-2*b*(1-t*t))*s.diff(g,t)+(3*b*t-b*b*(1-t*t))*g)
    ck(s.expand(f.subs(y,1-t*t)-g)==0)
    for (p,q,r),coef in s.Poly(f,b,y,t).terms(): ck(p-q<=k)

# Character-shift algebra, including inverse ratios and four-link products.
for a in range(1,13):
    for r in range(1,17):
        xs=[Q(a+i,r+1) for i in range(4)]
        cap=Q(1)
        for x in xs: cap*=1+x
        for signs in it.product((-1,1),repeat=4):
            u=Q(1)
            for x,sgn in zip(xs,signs): u*=(1+x)**sgn
            # u = r_sigma^2: (sqrt(u)-1/sqrt(u))^2 = u+1/u-2.
            ck(u+1/u-2<=(cap-1)**2)
            ck(1/cap<=u<=cap)

# Numerical checks of actual Bessel coefficients, not continuum enclosures.
for beta in (1,2,4,8,16,32,64,128):
    for j in range(0,65):
        lo=ive(j+1,beta); hi=ive(j+2,beta)
        ratio=lo/hi
        nc(1-1e-12<=ratio<=1+2*(j+2)/beta+1e-10)
print(f'{exact} exact rational/symbolic assertions, {numerical} numerical Bessel diagnostics PASS')
