"""TG91: exact dyadic conditional-reflection first moments and moving-law tests."""
import sympy as s
from random import Random
from itertools import product
Q=s.Rational
rng=Random(369)
count=0

def ck(x):
    global count
    assert x
    count+=1

def zero(A): return all(x==0 for x in A)
def pair(x,y,w): return (x.T*s.diag(*w)*y)[0]
def proj(labels,w,dw):
    p=s.zeros(len(w)); d=p.copy()
    for i,j in product(range(len(w)),repeat=2):
        if labels[i]==labels[j]:
            den=sum(w[k] for k in range(len(w)) if labels[k]==labels[i])
            dd=sum(dw[k] for k in range(len(w)) if labels[k]==labels[i])
            p[i,j]=w[j]/den; d[i,j]=dw[j]/den-w[j]*dd/den**2
    return p,d

# Scalar dyadic multiplier: q_n = sin(n theta)^2/(n^2 sin(theta)^2).
# Recurrence uses cos(2 n theta)=2 cos(n theta)^2-1.
for j in range(101):
    x=Q(j,100); q=Q(1); c=1-2*x; n=1
    for depth in range(7):
        q2=q*(1+c)/2
        ck(q-q2==n*n*x*q*q)
        ck(0<=x*q<=Q(1,n*n))
        ck(0<=q2<=q<=1)
        q=q2;c=2*c*c-1;n*=2

# Noncommuting conditional projections, with both moving on a true probability law.
for rep in range(16):
    size=6; I=s.eye(size)
    w=[Q(rng.randint(1,8)) for _ in range(size)]; w=[x/sum(w) for x in w]
    raw=[Q(rng.randint(-4,4)) for _ in w]; mean=sum(a*b for a,b in zip(w,raw))
    dw=[a*(b-mean) for a,b in zip(w,raw)]
    F,dF=proj([0,0,0,1,1,1],w,dw)
    B,dB=proj([0,1,2,0,1,2],w,dw)
    G=s.diag(*w); dG=s.diag(*dw)
    ck(zero(F*F-F)); ck(zero(B*B-B))
    ck(zero(dF*F+F*dF-dF));ck(zero(dB*B+B*dB-dB))
    U=-(2*B-I)*(2*F-I); dU=-2*dB*(2*F-I)-(2*B-I)*2*dF
    ck(zero(U.T*G*U-G));ck(zero(dU.T*G*U+U.T*dG*U+U.T*G*dU-dG))
    v=s.Matrix([rng.randint(-4,4) for _ in w]);dv=s.Matrix([rng.randint(-3,3) for _ in w])
    C=F*v; dC=dF*v+F*dv
    Y=B*s.Matrix([rng.randint(-4,4) for _ in w]); W=B*C
    K=F*B*F; KB=B*F*B
    norm=lambda x:pair(x,x,w)
    tangent=lambda x,dx:2*pair(x,dx,w)+pair(x,x,dw)
    n=1; Un=U; dUn=dU; q=I; qb=I; cf=I-2*K; cb=I-2*KB
    total=Q(0); totaldot=Q(0); signed=Q(0)
    for depth in range(4):
        R=(I-Un)*C/(2*n); dR=((I-Un)*dC-dUn*C)/(2*n)
        V=(I-Un)*R/2; dV=((I-Un)*dR-dUn*R)/2
        R2=(I+Un)*R/2; dR2=((I+Un)*dR+dUn*R)/2
        if depth==0: ck(zero(R-W))
        ck(norm(R)==pair(C,K*q*C,w)); ck(norm(R)<=norm(C)/n**2)
        ck(norm(R)==norm(V)+norm(R2));ck(tangent(R,dR)==tangent(V,dV)+tangent(R2,dR2))
        total+=norm(V);totaldot+=tangent(V,dV)
        ck(total+norm(R2)==norm(W));ck(totaldot+tangent(R2,dR2)==tangent(W,dB*C+B*dC))
        a=n*K*q*C; b=n*q*F*Y
        ck(norm(a)==norm(V));signed+=pair(a,b,w)
        qb2=qb*(I+cb)/2
        ck(signed+pair(W,qb2*Y,w)==pair(W,Y,w))
        ck(pair(W,qb2*Y,w)**2<=norm(C)*norm(Y)/(4*n*n))
        q=q*(I+cf)/2; qb=qb2; cf=2*cf*cf-I;cb=2*cb*cb-I
        dUn=dUn*Un+Un*dUn; Un=Un*Un;n*=2
# Endpoint angle estimate: for nonnegative component norms the inner
# product of the two reduced angle vectors dominates the projection overlap.
# Squared comparison avoids transcendental angle evaluations.
for a,b,c,d in product(range(1,8),repeat=4):
    # full squared norms a²+c², b²+d²; truncated a²,b²
    # a sqrt(a²+c²)+b sqrt(b²+d²) >= a²+b² by each term.
    ck(a*a*(a*a+c*c)>=a**4 and b*b*(b*b+d*d)>=b**4)
    N=a*a+b*b+c*c+d*d; P=a*a+b*b
    ck(abs(Q(a*a+c*c,N)-Q(a*a,P))<=Q(c*c+d*d,N))
print(f'{count} exact controls PASS')
