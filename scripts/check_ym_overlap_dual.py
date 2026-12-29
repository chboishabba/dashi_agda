from fractions import Fraction as F
from itertools import product

checks = 0
def ck(x):
    global checks
    assert x
    checks += 1

def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
def mp(a,n):
    r=[[F(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n): r=mm(r,a)
    return r

def inner(a,b,w):
    return sum(a[i][j]*b[i][j]*w[i][j] for i,j in product(range(len(a)),repeat=2))

def test(K,b,u,v,h):
    n=len(K); ij=list(product(range(n),repeat=2)); L=u+2*b+v
    kb,ks,kl,kc=[mp(K,t) for t in (b,L-b,L,L+b)]
    Z=sum(mp(K,2*L)[i][i] for i in range(n))
    w=[[kl[i][j]**2/Z for j in range(n)] for i in range(n)]
    wstar=[[ks[i][j]*kc[i][j]/Z for j in range(n)] for i in range(n)]
    ck(sum(map(sum,w))==sum(map(sum,wstar))==1)
    # V from its literal padded first contrast, and Y from the midpoint defect.
    H=[[h[i] if i==j else F(0) for j in range(n)] for i in range(n)]
    def sub(a,b):return [[a[i][j]-b[i][j] for j in range(n)] for i in range(n)]
    def add(a,b):return [[a[i][j]+b[i][j] for j in range(n)] for i in range(n)]
    X=mm(mm(mp(K,u+b//2),sub(mm(H,kb),mm(kb,H))),mp(K,v+b//2))
    Y=mm(mm(mp(K,u),sub(add(mm(mp(K,2*b),H),mm(H,mp(K,2*b))),[[2*x for x in row] for row in mm(mm(kb,H),kb)])),mp(K,v))
    f=[[X[i][j]/kl[i][j] for j in range(n)] for i in range(n)]
    D=inner(f,f,w); E=sum(y*y for row in Y for y in row)/Z
    def A(g):return [[sum(kb[i][k]*ks[k][j]*g[k][j] for k in range(n))/kl[i][j] for j in range(n)] for i in range(n)]
    def B(g):return [[sum(ks[i][k]*g[i][k]*kb[k][j] for k in range(n))/kl[i][j] for j in range(n)] for i in range(n)]
    def As(f):return [[sum(kb[k][i]*kl[k][j]*f[k][j] for k in range(n))/kc[i][j] for j in range(n)] for i in range(n)]
    def Bs(f):return [[sum(kl[i][k]*kb[j][k]*f[i][k] for k in range(n))/kc[i][j] for j in range(n)] for i in range(n)]
    one=[[F(1) for j in range(n)] for i in range(n)]
    ck(A(one)==B(one)==As(one)==Bs(one)==one)
    g=sub(As(f),Bs(f)); ng=inner(g,g,wstar)
    ck(inner(f,sub(A(g),B(g)),w)==ng)
    ck(inner(add(A(g),B(g)),add(A(g),B(g)),w)<=4*ng)
    ck(ng<=E)
    # A geometry partition of the overlap (unordered endpoint labels).
    gp=[[F(0) for j in range(n)] for i in range(n)]
    for i,j in ij:
        z=[(i,j)] if i==j else [(i,j),(j,i)]
        gp[i][j]=sum(wstar[k][l]*g[k][l] for k,l in z)/sum(wstar[k][l] for k,l in z)
    np=inner(gp,gp,wstar)
    ck(inner(f,sub(A(gp),B(gp)),w)==np)
    ck(np<=ng)
    # Explicit central-mark test: its difference is exactly the first contrast.
    raw=mm(mm(mp(K,u+b//2),H),mp(K,v+b//2))
    g0=[[-raw[i][j]/ks[i][j] for j in range(n)] for i in range(n)]
    ck(sub(A(g0),B(g0))==f)
    cost=inner(add(A(g0),B(g0)),add(A(g0),B(g0)),w)
    ck(D<=cost)
    ck(E*cost>=4*D*D) # physical spectral Cauchy, via exact central test
    if u==v:
        ck(all(f[i][j]==-f[j][i] for i,j in ij))
        ck(all(g[i][j]==g[j][i] for i,j in ij))

for n in (2,3):
    for m in (2,3,5,9):
        # positive definite, strictly positive, nonconstant row sums
        K=[[F((m+i+1) if i==j else 1, m+n+3) for j in range(n)] for i in range(n)]
        for b,u,v in product((2,4),(0,1,2),(0,1,2)):
            for h in ([F(i) for i in range(n)],[F((-1)**i) for i in range(n)]):test(K,b,u,v,h)
# Explicit slow family, b=2 with strictly positive transfer ratio close to 1.
for n in (8,16,32,64,128):
    y=F(n-1,n)**2
    c=(1-y)/(1+y)
    ck(c*c<F(4,n*n))
    ck((1+y)**2/(1-y)**2==1/(c*c))
print(checks,'exact rational assertions PASS')
