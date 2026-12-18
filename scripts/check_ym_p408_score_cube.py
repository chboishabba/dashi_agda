#!/usr/bin/env python3
"""Exact finite controls for the moving-vacuum score/refinement cube.
Synthetic reversible positive transfers, not continuous Wilson qualification.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
import sympy as s
rng=Random(408)
checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def powjet(Q,A,m):
    return Q**m, sum((Q**j*A*Q**(m-1-j) for j in range(m)),s.zeros(Q.rows))
def var(samples):
    mass=sum(w for w,x in samples); mu=sum(w*x for w,x in samples)/mass
    return sum(w*(x-mu)**2 for w,x in samples)/mass

for _ in range(8):
    n=3; one=s.ones(n,1); pi=s.Matrix([s.Rational(i,6) for i in (1,2,3)]); P=s.diag(*pi)
    W=P.copy()
    for i,j in ((0,1),(0,2),(1,2)):
        a=s.Rational(rng.randrange(1,5),60);W[i,j]=W[j,i]=a;W[i,i]-=a;W[j,j]-=a
    Q=(P.inv()*W)**2; W=P*Q; E=s.eye(n)-Q; Pi=one*pi.T
    U=s.Matrix(n,n,lambda i,j:rng.randrange(0,7)); U=U+U.T
    V=s.Matrix(n,n,lambda i,j:rng.randrange(0,3)); V=V+V.T # interior variance fixture
    def ew(M):return sum(W[i,j]*M[i,j] for i,j in product(range(n),repeat=2))
    mean=ew(U); g=mean*one-s.Matrix([sum(Q[i,j]*U[i,j] for j in range(n)) for i in range(n)])
    v=(E+Pi).inv()*g
    X=s.Matrix(n,n,lambda i,j:mean-U[i,j]+v[j]-v[i]); A=Q.multiply_elementwise(X)
    ck(A*one==s.zeros(n,1)); ck((pi.T*v)[0]==0)
    info=ew(X.multiply_elementwise(X)); full=info+ew(V)
    ck(info==ew((U-mean*s.ones(n)).multiply_elementwise(U-mean*s.ones(n)))+2*(v.T*P*E*v)[0])
    def block(m):
        R,B=powjet(Q,A,m); Wm=P*R
        X_m=s.Matrix(n,n,lambda i,j:B[i,j]/R[i,j]); im=sum(Wm[i,j]*X_m[i,j]**2 for i,j in product(range(n),repeat=2))
        sig=s.Matrix(n,n,lambda i,j:X_m[i,j]-v[j]+v[i])
        ck(sig==sig.T);ck(B*one==s.zeros(n,1));ck(im==sum(Wm[i,j]*sig[i,j]**2 for i,j in product(range(n),repeat=2))+2*(v.T*P*(s.eye(n)-R)*v)[0]);ck(0<=im<=m*info)
        return R,B,im
    R2,B2,I2=block(2);R3,B3,I3=block(3);R6,B6,I6=block(6)
    ck(powjet(R2,B2,3)==(R6,B6));ck(powjet(R3,B3,2)==(R6,B6))
    ck(3*I2>=I6);ck(2*I3>=I6)
    ck(3*(2*full-I2)+(3*I2-I6)==2*(3*full-I3)+(2*I3-I6)==6*full-I6)
    # Explicit stationary path sum at depth 3, including interior variance.
    mass={};weighted={};sq=0;cross=0
    for path in product(range(n),repeat=4):
        w=pi[path[0]];xi=[];vv=0
        for i,j in zip(path,path[1:]):w*=Q[i,j];xi.append(X[i,j]);vv+=V[i,j]
        h=sum(xi);k=(path[0],path[-1]);mass[k]=mass.get(k,0)+w;weighted[k]=weighted.get(k,0)+w*h;sq+=w*(h*h+vv);cross+=w*(xi[0]*xi[1]+xi[0]*xi[2]+xi[1]*xi[2])
    ck(cross==0);ck(sq==3*full);ck(sum(weighted[k]**2/mass[k] for k in mass)==I3)
    for i,j in mass:ck(weighted[i,j]/mass[i,j]==B3[i,j]/R3[i,j])
    # Original finite closed path (no stationary endpoint substitution).
    paths=[];groups={}
    for a,b,c,d in product(range(n),repeat=4):
        p=Q[a,b]*Q[b,c]*Q[c,d]*Q[d,a]; z=U[a,b]+U[b,c]+U[c,d]+U[d,a]
        paths.append((p,z));groups.setdefault((a,c),[]).append((p,z))
    Z=sum(w for w,z in paths);ck(Z==s.trace(Q**4));mu=sum(w*z for w,z in paths)/Z
    means=[];removed=0
    for (a,c),items in groups.items():
        w=sum(p for p,z in items);m=sum(p*z for p,z in items)/w
        means.append((w,m));removed+=w*var(items)/Z
        # Separate bridge variances on both arcs.
        left=[(Q[a,b]*Q[b,c],U[a,b]+U[b,c]) for b in range(n)]
        right=[(Q[c,d]*Q[d,a],U[c,d]+U[d,a]) for d in range(n)]
        ck(var(items)==var(left)+var(right))
    ck(var(paths)==var(means)+removed)
    # Marked covariance derivative and sharp signed interval on the closed law.
    cov=0;low=0;high=0
    for (a,c),items in groups.items():
        # Any real endpoint contrast, centered on actual periodic law.
        C=s.Rational(a*c)-sum(w*k[0]*k[1] for k,w in ((k,sum(p for p,z in it)) for k,it in groups.items()))/Z
        for w,z in items:
            l=z/2;h=z+1;cov+=w*z*C/Z
            low+=w*(l*max(C,0)-h*max(-C,0))/Z;high+=w*(h*max(C,0)-l*max(-C,0))/Z
    ck(low<=cov<=high)
# Full signed loop observable, not absolute trace. Synthetic finite reference.
for _ in range(50):
    weights=[F(rng.randrange(1,10)) for i in range(3)];weights=[w/sum(weights) for w in weights]
    L=[F(1),F(rng.randrange(-5,6),5),F(rng.randrange(0,6),5)]
    R=sum(w*l for w,l in zip(weights,L))
    if not 0<R<=1:continue
    d=1-R; prev=F(0)
    for N in (1,2,3,6):
        power=sum((d**j/F(j) for j in range(1,N+1)),F(0))
        ck(power>=prev);prev=power
        direct=sum((weights[i]*(1-L[i]) for i in range(3)),F(0))
        ck(direct==d)
        more=sum((d**j/F(j) for j in range(N+1,2*N+1)),F(0))
        ck(0<=more<=d**N*power)
    ck(sum(weights[i]*weights[j]*(1-L[i])*(1-L[j]) for i,j in product(range(3),repeat=2))==d*d)
print(f'{checks} total exact rational assertions PASS')
