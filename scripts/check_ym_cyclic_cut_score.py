"""TG74: exact C3 cut transport, original temporal Wilson fixture, no gap claim."""
from itertools import product, permutations
from fractions import Fraction as F
import sympy as S
import numpy as np

checks=0
def ck(x):
    global checks
    assert x
    checks+=1
# Eisenstein arithmetic: a+b*zeta, zeta^2=-1-zeta.
zero=(F(0),F(0)); one=(F(1),F(0)); z=[one,(F(0),F(1)),(F(-1),F(-1))]
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sc(a,b):return (a[0]*b,a[1]*b)
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]-a[1]*b[1])
def norm(a):return a[0]**2-a[0]*a[1]+a[1]**2
def esum(xs):
    q=zero
    for a in xs:q=add(q,a)
    return q
def phase(xs):return esum(sc(z[i],x) for i,x in enumerate(xs))
# Sharp three-state contraction: rational positive weight controls.
for a,b,c in product(range(1,13),repeat=3):
    w=(a,b,c);p=[F(x,sum(w)) for x in w];R=F(max(w),min(w));rho=norm(phase(p))
    ck(rho==sum((p[i]-p[j])**2 for i,j in [(0,1),(0,2),(1,2)])/2)
    ck(rho<=((R-1)/(R+2))**2)
    if w.count(min(w))>=2:ck(rho==((R-1)/(R+2))**2)
# Two independent actions on four antipodal arm pairs (0 temporal, 1..3 spatial).
I=S.eye(8); C=S.zeros(8); P=S.zeros(8)
for i in range(4):
    for a in range(2):
        C[2*((i%3)+1 if i else 0)+a,2*i+a]=1
        P[2*i+1-a,2*i+a]=1
ck(C**3==I);ck(P**2==I);ck(C*P==P*C)
Q=(I+C+C*C)/3
for sign in (1,-1):
    T=(I+sign*P)/2
    ck((Q*T).rank()==2);ck(((I-Q)*T).rank()==2)
    ck(Q*T*T==Q*T)
# Arbitrary exact adjacency of the root star: permutation equivariance, not commutation.
A=S.zeros(8)
for i,j in permutations(range(8),2):
    if i//2!=j//2:A[i,j]=(i+j+1)*(abs(i-j)+1)
ck(A==A.T);ck(C*A*C.T!=A);ck(P*A*P.T!=A)
ck(C*P*A*P.T*C.T==P*C*A*C.T*P.T)
# Exact temporal Wilson plaquette fixture: spatial links q_t in a periodic blank arc,
# all temporal and other spatial links fixed to identity. Each q_t^r unit quaternion.
# Spatial face factors depend on a single time triple, hence invariant under shifts.
# beta=log(2) gives rational weights 2^(q dot q'), with trace 0,+/-1.
axes=[tuple(int(i==j) for j in range(4)) for i in range(4)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
triples=[(axes[0],axes[1],axes[2]),(axes[0],axes[2],axes[1]),(axes[1],axes[2],axes[3]),(axes[0],axes[1],axes[3]),(axes[2],axes[0],axes[1]),(axes[0],axes[1],axes[2])]
n=len(triples); cuts=[{0,1,2},{1}]; Y=[tuple(int(t in cut) for t in range(n)) for cut in cuts]
def shift(x,b):return tuple((x[t]+sum(b[i]*Y[i][t] for i in range(2)))%3 for t in range(n))
def q(t,r,x):return triples[t][(r+x[t])%3]
def field(x,t):return sum(dot(q(t,r,x),q((t+1)%n,r,x)) for r in range(3))
def weight(x):return F(2)**sum(field(x,t) for t in range(n))
# Each cut affects a disjoint inventory of original temporal faces.
Csets=[{t for t in range(n) if y[t]!=y[(t+1)%n]} for y in Y]
ck(not Csets[0]&Csets[1]);ck(all(y[1] and not y[4] for y in Y))
# Individual cyclic Fourier modes of literal gauge-invariant scalar plaquette trace marks
# with other links fixed identity, and original energy score on each temporal edge.
def mark(x,t):return phase([q(t,r,x)[0] for r in range(3)])
def score(x,t):return phase([1-dot(q(t,r,x),q((t+1)%n,r,x)) for r in range(3)])
def integrand(x,t):return mul(mul(mark(x,1),mark(x,4)),score(x,t))
# Full orbit decomposition and direct vs product cut transport. 81 cut complements.
seen=set();direct=[zero]*n;reduced=[zero]*n;Z=F(0)
for x in product(range(3),repeat=n):
    if x in seen:continue
    xs={b:shift(x,b) for b in product(range(3),repeat=2)}
    seen.update(xs.values());w0=weight(x);ws={b:weight(y) for b,y in xs.items()}
    u=[ws[1,0]/w0,ws[2,0]/w0];v=[ws[0,1]/w0,ws[0,2]/w0];weights=[[one[0],*u],[one[0],*v]]
    for b in xs:ck(ws[b]==w0*weights[0][b[0]]*weights[1][b[1]])
    Z+=sum(ws.values())
    for t in range(n):
        direct_piece=esum(sc(integrand(y,t),ws[b]) for b,y in xs.items());direct[t]=add(direct[t],direct_piece)
        good=[i for i in range(2) if t not in Csets[i]];bad=[i for i in range(2) if t in Csets[i]]
        # For every unstraddled cut, the entire triple carries charge 1 or 2.
        charges={i:(1+int(t in cuts[i]))%3 for i in good}
        ck(all(charges.values()))
        subtotal=zero
        for bb in product(range(3),repeat=len(bad)):
            b=[0,0]
            for i,k in zip(bad,bb):b[i]=k
            y=shift(x,b);amp=integrand(y,t);pw=w0
            for i in bad:pw*=weights[i][b[i]]
            # Forward local index shift multiplies the Fourier mark by zeta^-1.
            for i in good:
                for k in range(3):
                    b2=b.copy();b2[i]=k
                    ck(integrand(shift(x,b2),t)==mul(amp,z[(-charges[i]*k)%3]))
            # Keep the character check above independent of multiplying cut factors.
            for i in good:amp=mul(amp,esum(sc(z[(-charges[i]*k)%3],weights[i][k]) for k in range(3)))
            subtotal=add(subtotal,sc(amp,pw))
        ck(subtotal==direct_piece);reduced[t]=add(reduced[t],subtotal)
ck(len(seen)==3**n);ck(direct==reduced);ck(Z>0)
# Fourier cross-correlation identity on actual 4-real quaternion coordinates.
for x,y in product(triples,repeat=2):
    H=[sum(dot(x[r],y[(r+b)%3]) for r in range(3)) for b in range(3)]
    X=[phase([x[r][i] for r in range(3)]) for i in range(4)]
    Yf=[phase([y[r][i] for r in range(3)]) for i in range(4)]
    conj=lambda a:(a[0]-a[1],-a[1])
    ck(phase(H)==esum(mul(conj(a),b) for a,b in zip(X,Yf)))
# Cubic covariance identity for zero mean marks; exact finite rational original law.
for k in range(1,21):
    p=[F(1,5),F(2,5),F(2,5)];f=[F(k),F(2),F(-1)];g=[F(3),F(-k),F(1)];a=[F(1),F(5),F(k)]
    mean=lambda xs:sum(pi*xi for pi,xi in zip(p,xs))
    f=[v-mean(f) for v in f];g=[v-mean(g) for v in g]
    direct_cov=mean([fi*gi*ai for fi,gi,ai in zip(f,g,a)])-mean([fi*gi for fi,gi in zip(f,g)])*mean(a)
    cubic=zero
    for r in product(range(3),repeat=3):
        v=mul(mul(phase([f[i] for i in r]),phase([g[i] for i in r])),phase([a[i] for i in r]))
        cubic=add(cubic,sc(v,p[r[0]]*p[r[1]]*p[r[2]]))
    ck(cubic==sc(one,3*direct_cov))
# Pure gauge cyclic source screen: g^3 central, literal plaquette hybrid traces.
# SU2 order-3 element q=(-1/2,sqrt(3)/2,0,0) in exact symbolic coordinates.
def qm(a,b):
    av=a[1:4,0];bv=b[1:4,0]
    return S.simplify(S.Matrix([a[0]*b[0]-av.dot(bv),*(a[0]*bv+b[0]*av+av.cross(bv))]))
def qc(a):return S.Matrix([a[0],-a[1],-a[2],-a[3]])
qi=S.eye(4)[:,0];g0=S.Matrix([-S.Rational(1,2),S.sqrt(3)/2,0,0]);g=[g0,qi,qc(g0),g0]
base=[S.eye(4)[:,i] for i in range(4)]
rep=[base]
for k in range(3):rep.append([qm(qm(g[i],rep[-1][i]),qc(g[(i+1)%4])) for i in range(4)])
ck(rep[3]==rep[0])
# All 81 hybrid choices: cyclic phase zero even for noncommuting source loops.
for x in product(range(3),repeat=4):
    traces=[]
    for k in range(3):
        q0=qi
        for i in range(4):q0=qm(q0,rep[(x[i]+k)%3][i])
        traces.append(q0[0])
    ck(traces[0]==traces[1]==traces[2])
print('TG74 controls PASS:',checks)
