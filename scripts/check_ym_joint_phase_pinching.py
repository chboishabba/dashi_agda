from fractions import Fraction as F
from random import Random
from itertools import product
from math import isqrt
rng=Random(158)
n=9
q=[i//3 for i in range(n)]
v=[i%3 for i in range(n)]
checks=0
def check(x):
    global checks
    assert x
    checks+=1
def mat(f): return [[F(f(i,j)) for j in range(n)] for i in range(n)]
def tr(A): return sum(A[i][i] for i in range(n))
def T(A): return [list(x) for x in zip(*A)]
def mul(A,B): return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in range(n)))
def sub(A,B): return mat(lambda i,j:A[i][j]-B[i][j])
def norm2(A): return sum(x*x for row in A for x in row)
def G(S,H): return tr(mul(mul(mul(S,H),S),T(H)))
def rootupper(x):
    k=10**7
    return F(isqrt(x.numerator*k*k//x.denominator)+1,k)
for case in range(100):
    c=1+case%2
    B=[[rng.randrange(-3,4) for j in range(3)] for i in range(3)]
    B=[[B[i][j]+B[j][i] for j in range(3)] for i in range(3)]
    if case%4==0: B=[[B[i][j] if i==j else 0 for j in range(3)] for i in range(3)]
    H=mat(lambda i,j:B[v[i]][v[j]] if (q[i]-q[j])%3==c else 0)
    check(mul(H,T(H))==mul(T(H),H))
    # Orthogonal spectral packets: each q block has a rational rotated rank-one projector.
    P=mat(lambda i,j:([F(3,5),F(4,5),F(0)][v[i]]*[F(3,5),F(4,5),F(0)][v[j]]) if q[i]==q[j] else 0)
    I=mat(lambda i,j:i==j)
    check(mul(P,P)==P)
    Ps=[P,sub(I,P)]
    total=F(0); approx=F(0); bound=F(0); M=F(0); Mp=F(0); E=F(0)
    for k,P in enumerate(Ps):
        S=mat(lambda i,j:P[i][j]*(q[i]+1+k))
        A=mat(lambda i,j:S[i][j] if v[i]==v[j] else 0)
        R=sub(S,A)
        g=G(S,H); gp=G(A,H)
        m=norm2(mul(S,H)); mp=norm2(mul(A,H)); e=norm2(mul(R,H))
        check(g>=0 and gp>=0)
        # |g-gp| <= sqrt(e)*(sqrt(m)+sqrt(mp)); rational squared test.
        y=(g-gp)**2-e*(m+mp)
        check(y<=0 or y*y<=4*e*e*m*mp)
        check(norm2(R)*3==sum(3*S[i][j]**2 for i,j in product(range(n),repeat=2) if v[i]!=v[j]))
        if case%4==0: check(abs(g-gp)<=e)
        # A is diagonal in this fixture, so exact native joint weights.
        mass=[A[i][i]**2*sum(x*x for x in H[i]) for i in range(n)]
        check(sum(mass)==mp)
        good=sum(A[i][i]*A[j][j]*H[i][j]**2 for i,j in product(range(n),repeat=2) if v[i]==v[j])
        bad=gp-good
        bo=sum(A[i][i]**2*H[i][j]**2 for i,j in product(range(n),repeat=2) if v[i]!=v[j])
        bi=sum(A[j][j]**2*H[i][j]**2 for i,j in product(range(n),repeat=2) if v[i]!=v[j])
        check(bad>=0 and bad*bad<=bo*bi)
        deficit=F(0)
        for j in range(3):
            a=[mass[3*r+j] for r in range(3)]; t=sum(a)
            z2=sum(x*x for x in a)-sum(a[r]*a[(r+1)%3] for r in range(3))
            if t: deficit+=z2/(2*t)
            for r in range(3):
                x=A[3*r+j][3*r+j]*A[3*((r-c)%3)+j][3*((r-c)%3)+j]*H[3*r+j][3*((r-c)%3)+j]**2
                check(x*x<=a[r]*a[(r-c)%3])
        check(good<=mp-deficit)
        total+=g; approx+=gp; bound+=mp-deficit+rootupper(bo*bi); M+=m; Mp+=mp; E+=e
    y=(total-approx)**2-E*(M+Mp)
    check(y<=0 or y*y<=4*E*E*M*Mp)
    check(total<=bound+rootupper(E)*(rootupper(M)+rootupper(Mp)))
# Uniform q and q+v marginals can hide complete conditional imbalance.
a=[[F(int(i==j),3) for j in range(3)] for i in range(3)]
check([sum(row) for row in a]==[F(1,3)]*3)
check([sum(a[i][j] for i,j in product(range(3),repeat=2) if (i+j)%3==r) for r in range(3)]==[F(1,3)]*3)
check(sum(a[i][j]*a[(i-1)%3][j] for i,j in product(range(3),repeat=2))==0)
print(f'{checks} exact rational assertions PASS')
