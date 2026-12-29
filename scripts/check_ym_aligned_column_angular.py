"""Exact algebra controls for PM22–24; not a continuum mass gap test."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import sympy as S

checks=0
def ck(x):
    global checks
    assert x
    checks+=1

# Actual S^3 Haar polynomial moments. Verify global rotation Ward
# coefficient by coefficient for the continuous interacting cyclic column.
# Polynomial dictionaries use exponents in 4*N real coordinates.
def mul(p,q):
    out={}
    for a,x in p.items():
        for b,y in q.items():
            z=tuple(i+j for i,j in zip(a,b))
            out[z]=out.get(z,F(0))+x*y
    return {k:v for k,v in out.items() if v}

def mom(e):
    if any(x%2 for x in e): return F(0)
    d=sum(e)//2
    top=1
    for x in e:
        for j in range(1,x,2): top*=j
    return F(top,2**d*factorial(d+1))

def integ(p,N):
    out=F(0)
    for a,v in p.items():
        for t in range(N):
            v*=mom(a[4*t:4*t+4])
            if not v: break
        out+=v
    return out

for N in (2,3):
    zero=(0,)*(4*N)
    def var(t,a):
        e=list(zero); e[4*t+a]=1; return {tuple(e):F(1)}
    def add(p,q,c=F(1)):
        p=p.copy()
        for a,v in q.items(): p[a]=p.get(a,F(0))+c*v
        return {k:v for k,v in p.items() if v}
    for beta,B in [(F(1,2),[F(t+1,3) for t in range(N)]),(F(3,2),[F(2) for _ in range(N)])]:
        V={}
        for t in range(N):
            V=add(V,var(t,0),B[t])
            for a in range(4): V=add(V,mul(var(t,a),var((t+1)%N,a)),beta)
        powers=[{zero:F(1)}]
        for k in range(1,5): powers.append(mul(powers[-1],V))
        for k in range(5):
            for t in range(N):
                lhs=integ(mul(var(t,0),powers[k]),N)
                for a in range(1,4):
                    rhs=F(0) if k==0 else k*sum(B[u]*integ(mul(mul(var(t,a),var(u,a)),powers[k-1]),N) for u in range(N))
                    ck(lhs==rhs)

# Positive transverse sign correlations on conditional ferromagnetic cyclic
# Ising signs, with rational edge Boltzmann ratios (exact finite controls).
for N in range(3,8):
    for seed in range(4):
        weights=[F(1+(i+seed)%5) for i in range(N)]
        Z=F(0); C=[[F(0) for _ in range(N)] for _ in range(N)]
        for sig in product((-1,1),repeat=N):
            w=F(1)
            for i in range(N):
                if sig[i]==sig[(i+1)%N]: w*=weights[i]
            Z+=w
            for i in range(N):
                for j in range(N): C[i][j]+=w*sig[i]*sig[j]
        for i in range(N):
            for j in range(N): ck(0<=C[i][j]<=Z)

# Exact row normalization, detailed balance, and Dirichlet identity on
# positive covariance controls, with m=C B as supplied by the Ward identity.
for N in range(2,8):
    for seed in range(8):
        B=[F(i+1,seed+1) for i in range(N)]
        v=[F((i+seed)%4+1,3) for i in range(N)]
        C=[[v[i]*v[j]+(F(i+1) if i==j else 0) for j in range(N)] for i in range(N)]
        m=[sum(C[i][j]*B[j] for j in range(N)) for i in range(N)]
        P=[[C[i][j]*B[j]/m[i] for j in range(N)] for i in range(N)]
        pi=[B[i]*m[i] for i in range(N)]
        x=[F((-1)**i*(i+1),seed+2) for i in range(N)]
        for i in range(N):
            ck(sum(P[i])==1)
            for j in range(N): ck(pi[i]*P[i][j]==pi[j]*P[j][i])
        lhs=sum(pi[i]*x[i]*(x[i]-sum(P[i][j]*x[j] for j in range(N))) for i in range(N))
        rhs=sum(pi[i]*P[i][j]*(x[i]-x[j])**2 for i in range(N) for j in range(N))/2
        ck(lhs==rhs)

# Exact complex/quaternion helical fields, literal opposite links, periodic
# transverse angles on 3,4,6,8,12-site circles with nonzero curvature.
for L in (3,4,6,8,12):
    c=S.cos(2*S.pi/L); d=S.sin(2*S.pi/L)
    # one transverse axis winds, the other is constant; total resultant positive.
    z=S.simplify(c+S.I*d)
    ck(S.simplify(z**L)==1)
    ck(c+1>0)
    for j in range(L):
        q=S.expand_complex(z**j)
        qp=S.expand_complex(z**((j+1)%L)); qm=S.expand_complex(z**((j-1)%L))
        ck(S.simplify(qp+qm+2*q-2*(1+c)*q)==0)
        ck(S.simplify(S.re(S.conjugate(q)*qp)-c)==0)
        ck(1-c>0)
print(f'{checks} exact assertions PASS')
