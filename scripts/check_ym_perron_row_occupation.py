"""TG154 finite exact row jets and periodic spectral occupation controls."""
from fractions import Fraction as F
from itertools import product
from random import Random

rng = Random(154)
checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

def dot(u, v):
    return sum(a*b for a, b in zip(u, v))

def outer(u, v):
    return tuple(tuple(a*b for b in v) for a in u)

def contract(A, B):
    return sum(dot(a,b) for a,b in zip(A,B))

def sym(n):
    A = [[F(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            A[i][j] = A[j][i] = F(rng.randint(-5,5),3)
    return tuple(tuple(r) for r in A)

# Arbitrary positive finite incoming row jets. These are exact log-derivative
# data, not samples of a Wilson field or a proof of Perron existence.
for seed in range(160):
    n, m = 3, 5
    beta = F(1+seed%7)
    w = [rng.randint(1,9) for _ in range(m)]
    p = [F(a,sum(w)) for a in w]
    s = tuple(F(rng.randint(-4,4),3) for _ in range(n))
    ds, H = sym(n), sym(n)
    divH = tuple(F(rng.randint(-4,4),3) for _ in range(n))
    u = [tuple(F(rng.randint(-5,5),4) for _ in range(n)) for _ in range(m)]
    du = [sym(n) for _ in range(m)]
    L = [tuple(s[i]/2+x[i] for i in range(n)) for x in u]
    J = [tuple(tuple(ds[i][j]/2+D[i][j] for j in range(n)) for i in range(n)) for D in du]
    r = tuple(sum(p[k]*L[k][i] for k in range(m)) for i in range(n))
    C = tuple(tuple(sum(p[k]*(L[k][i]-r[i])*(L[k][j]-r[j]) for k in range(m)) for j in range(n)) for i in range(n))
    Dlog = tuple(tuple(beta*sum(p[k]*J[k][i][j] for k in range(m))+beta**2*C[i][j] for j in range(n)) for i in range(n))
    Dpsi = tuple(tuple(Dlog[i][j]+beta**2*r[i]*r[j] for j in range(n)) for i in range(n))
    direct = -(beta*dot(divH,r)+contract(H,Dpsi))/beta**2
    G = [contract(H,outer(L[k],L[k]))+(dot(divH,L[k])+contract(H,J[k]))/beta for k in range(m)]
    check(direct == -sum(p[k]*G[k] for k in range(m)))
    for i,j in product(range(n),repeat=2):
        check(Dpsi[i][j] == sum(p[k]*(beta*J[k][i][j]+beta**2*L[k][i]*L[k][j]) for k in range(m)))
    # Two separately drawn rows at the SAME central state: product of means.
    check(direct**2 == sum(p[i]*p[j]*G[i]*G[j] for i,j in product(range(m),repeat=2)))
    check(direct**2 <= sum(p[k]*G[k]**2 for k in range(m)))

# Reversible finite row algebra: a divergence-like form R kills constants;
# local row source G=-(R+W)T / T entrywise. This tests the exact signed
# identities after Perron conjugation, not continuous kernel derivatives.
def matmul(A,B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(len(A))) for j in range(len(A))) for i in range(len(A)))

def matadd(A,B,s=1):
    return tuple(tuple(a+s*b for a,b in zip(x,y)) for x,y in zip(A,B))

for seed in range(24):
    n=4
    w=[rng.randint(1,9) for _ in range(n)]
    pi=tuple(F(x,sum(w)) for x in w)
    T=tuple(tuple(F(i==j,2)+pi[j]/2 for j in range(n)) for i in range(n))
    C=sym(n)
    R=tuple(tuple(-C[i][j]/pi[i] if i!=j else sum(C[i][k] for k in range(n) if k!=i)/pi[i] for j in range(n)) for i in range(n))
    W=tuple(tuple(F(rng.randint(-3,3)) if i==j else F(0) for j in range(n)) for i in range(n))
    TG=tuple(tuple(-x for x in row) for row in matmul(matadd(R,W),T))
    G=tuple(tuple(TG[i][j]/T[i][j] for j in range(n)) for i in range(n))
    mean=tuple(sum(T[i][j]*G[i][j] for j in range(n)) for i in range(n))
    check(all(mean[i]==-W[i][i] for i in range(n)))
    cov=matadd(TG,matmul(W,T))
    check(cov==tuple(tuple(-x for x in row) for row in matmul(R,T)))
    check(matmul(T,TG)==tuple(tuple(-x for x in row) for row in matmul(matmul(T,matadd(R,W)),T)))
    adj=tuple(tuple(pi[j]*TG[j][i]/pi[i] for j in range(n)) for i in range(n))
    check(matmul(T,TG)==matmul(adj,T))
    for f in product((-1,0,1),repeat=n):
        for i in range(n):
            ef=dot(T[i],f)
            vv=sum(T[i][j]*(f[j]-ef)**2 for j in range(n))
            gg=sum(T[i][j]*(G[i][j]-mean[i])**2 for j in range(n))
            cc=sum(T[i][j]*(G[i][j]-mean[i])*(f[j]-ef) for j in range(n))
            check(cc==dot(cov[i],f))
            check(cc*cc<=vv*gg)

# Eigenvalues and real symmetric excitation matrix B. Norm bound c from the
# largest absolute row sum. All weights include the original full-period Z.
for seed in range(18):
    lam = sorted([F(1),F(9,10),F(3,4),F(3,4),F(1,2),F(1+seed%4,10)], reverse=True)
    n = len(lam)
    B, h = sym(n), sym(n)
    c = max(sum(abs(x) for x in row) for row in B)
    hc = max(sum(abs(x) for x in row) for row in h)
    delta = [1-x*x for x in lam]
    for l,r in ((1,1),(1,3),(3,1),(2,4),(4,2)):
        length=l+r+2
        Z=sum(x**(2*length) for x in lam)
        omega=[x**(2*length)/Z for x in lam]
        check(sum(omega)==1)
        for v in (F(1),F(9,10),F(3,4),F(1,2),F(1,10)):
            near=lambda i,j: min(lam[i],lam[j])>=v*max(lam[i],lam[j])
            ordered=lambda i,j: i<=j and near(i,j)
            R=sum(lam[i]**(2*l)*lam[j]**(2*r)*delta[i]*delta[j]*B[i][j]**2/Z for i,j in product(range(n),repeat=2) if near(i,j))
            m=[sum(B[i][j]**2 for j in range(n) if ordered(i,j)) for i in range(n)]
            check(all(x<=c*c for x in m))
            w=[omega[i]*delta[i]*(1-(v*lam[i])**2)/lam[i]**4 for i in range(n)]
            local=2*sum(x*y for x,y in zip(w,m))
            global_bound=2*c*c*sum(w)
            check(R<=local<=global_bound)
            for t in (F(1),F(3,4),F(1,2)):
                tail=sum(omega[i]/lam[i]**4 for i in range(n) if lam[i]<t)
                low=sum(omega[i] for i in range(n) if lam[i]>=t)
                split=2*c*c*(low*(1-t*t)*(1-(v*t)**2)/t**4+tail)
                check(global_bound<=split)
            # Complete signed force minus excitation equals the actual A.
            # The independent reference bound uses the original occupation,
            # without the inverse fourth power because A has two T factors.
            A=sum(lam[i]**(2*l)*lam[j]**(2*r)*(lam[i]-lam[j])**4*h[i][j]**2/Z for i,j in product(range(n),repeat=2) if near(i,j))
            hm=[sum(h[i][j]**2 for j in range(n) if ordered(i,j)) for i in range(n)]
            check(A<=2*(1-v)**4*sum(omega[i]*hm[i] for i in range(n)))
            check(A<=2*(1-v)**4*hc*hc)
            if v==1:
                check(A==0)
                check(R>0)
print(f'{checks} exact rational assertions PASS')
