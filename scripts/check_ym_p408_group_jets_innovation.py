import sympy as s
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F

def vec(A):
    return s.Matrix([s.re(x) for x in A]+[s.im(x) for x in A])
def su(n):
    out=[]
    for i,j in combinations(range(n),2):
        A=s.zeros(n); A[i,j]=1; A[j,i]=-1; out.append(A)
        A=s.zeros(n); A[i,j]=s.I; A[j,i]=s.I; out.append(A)
    for i in range(n-1):
        A=s.zeros(n); A[i,i]=s.I; A[n-1,n-1]=-s.I; out.append(A)
    return out
for n in (2,3,4):
    B=su(n); cols=list(map(vec,B)); r1=s.Matrix.hstack(*cols).rank()
    for i,j in combinations_with_replacement(range(len(B)),2):
        cols.append(vec(B[i]*B[j]+B[j]*B[i]))
    r2=s.Matrix.hstack(*cols).rank()
    # One cubic with nonzero imaginary trace supplies the remaining direction.
    if n>=3:
        H=s.diag(s.I,s.I,-2*s.I,*([0]*(n-3)))
        cols.append(vec(H**3))
    r3=s.Matrix.hstack(*cols).rank()
    assert (r1,r2,r3)==((3,4,4) if n==2 else (n*n-1,2*n*n-1,2*n*n))
    print('SU',n,'jet ranks',r1,r2,r3)
checks=0
for n in range(1,101):
    m=F(n**n,(n+1)**(n+1))
    for j in range(101):
        x=F(j,100)
        assert x**n*(1-x)<=m<=F(1,n+1)
        checks+=1
print('spectral maximum checks',checks)
# Exact noncommuting conditional projections on a nonuniform stationary law.
checks2=0
def ck(v):
    global checks2
    assert v
    checks2+=1
for masses in ((1,2,3,4),(2,5,1,3),(3,3,2,1)):
    W=s.diag(*masses); I=s.eye(4)
    def proj(parts):
        return s.Matrix(4,4,lambda i,j: next((s.Rational(masses[j],sum(masses[k] for k in p)) for p in parts if i in p and j in p),0))
    K1=proj(((0,1),(2,3))); K2=proj(((0,2),(1,3))); K3=proj(((0,3),(1,2)))
    K=(K1+K2+K3)/3; P=I/4+K/2+K1/4; B=I-K
    def psd(A):
        A=W*A; ck(A==A.T)
        for k in range(1,5):
            for ix in combinations(range(4),k):ck(A.extract(ix,ix).det()>=0)
    ck(P*K!=K*P); psd(P); psd(B); psd(2*(I-P)-B)
    for n in (2,4,6,10,16):
        Q=P**(n//2); m=s.Rational(n**n,(n+1)**(n+1))
        psd(2*m*I-Q*B*Q)
        for j in (1,2,3,5):
            Bj=I-K**j
            psd(j*B-Bj); psd(2*j*m*I-Q*Bj*Q)
            for f in (s.Matrix([1,-2,3,-4]),s.Matrix([1,1,-1,0])):
                v=Q*Bj*f
                ck((v.T*W*v)[0]<=2*j*m*(f.T*W*Bj*f)[0])
print('noncommuting bridge checks',checks2)
