from fractions import Fraction as F
from itertools import product

checks = 0

def check(x):
    global checks
    assert x
    checks += 1

def mean(p, x):
    return sum(a*b for a,b in zip(p,x))

def cov(p,x,y):
    return mean(p,[a*b for a,b in zip(x,y)])-mean(p,x)*mean(p,y)

def cum(p,x,y,z):
    return mean(p,[(a-mean(p,x))*(b-mean(p,y))*(c-mean(p,z)) for a,b,c in zip(x,y,z)])

def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def power(a,n):
    r=[[F(i==j) for j in range(len(a))] for i in range(len(a))]
    for _ in range(n): r=mul(r,a)
    return r

def bridge(k,h,b,u,v):
    n=len(k); L=u+2*b+v; ks=[power(k,i) for i in range(L+1)]
    H=[[h[i]*F(i==j) for j in range(n)] for i in range(n)]
    M=[mul(mul(ks[u+i*b//2],H),ks[L-u-i*b//2]) for i in range(5)]
    A=ks[L]; Z=sum(x*x for row in A for x in row)
    p=[A[i][j]**2/Z for i,j in product(range(n),repeat=2)]
    U=[(M[0][i][j]-2*M[2][i][j]+M[4][i][j])/A[i][j] for i,j in product(range(n),repeat=2)]
    V=[(M[1][i][j]-M[3][i][j])/A[i][j] for i,j in product(range(n),repeat=2)]
    E=mean(p,[x*x for x in U]); D=mean(p,[x*x for x in V]); check(D>0)
    check(mean(p,U)==mean(p,V)==0)
    check(mean(p,[x*x-E/D*y*y for x,y in zip(U,V)])==0)
    return E/D

# Coupled two-spin transfer, with nonconstant spatial magnetic weights.
for t,c,b,u,v in product((2,3,5),(2,3),(2,4),(0,1),(0,2)):
    states=list(product((0,1),repeat=2)); w=[c if a==b else 1 for a,b in states]
    k=[[F(w[i]*w[j]*t**sum(x==y for x,y in zip(a,z))) for j,z in enumerate(states)] for i,a in enumerate(states)]
    bridge(k,[F(1 if a==b else -1) for a,b in states],b,u,v)

# Exact physical-clock slow transfer: b=2n and eigenvalue 1-1/n^2.
for n in (2,4,8,16,32,64):
    l=1-F(1,n*n); k=[[ (1+l)/2,(1-l)/2],[(1-l)/2,(1+l)/2]]
    r=bridge(k,[F(1),F(-1)],2*n,0,0)
    check(r==(1-l**(2*n))**2/l**(2*n))
    check(r<=F(16,n*n))

# Conditional score Schur: complete normalized finite joint law, two endpoint
# labels and a hidden label. Exact score and Hessian at an auxiliary source.
for seed in range(1,31):
    states=list(product(range(2),repeat=3)); raw=[F(1+(seed*(i+1)+i*i)%13) for i in range(8)]
    p=[w/sum(raw) for w in raw]
    a=[F((i*i+seed*i)%11-5) for i in range(8)]
    b=[F((i+seed)**3%17-8) for i in range(8)]
    h=[F((i*3+seed)%7-3) for i in range(8)]
    z=[F((i+seed)%5-2) for i in range(8)]
    ps=[]; A=[]; B=[]; H=[]; C=[]; M=[]
    for j in range(0,8,2):
        q=sum(p[j:j+2]); pp=[x/q for x in p[j:j+2]]
        ps.append(q); A.append(mean(pp,a[j:j+2])); B.append(mean(pp,b[j:j+2])); M.append(mean(pp,z[j:j+2]))
        C.append(cov(pp,a[j:j+2],b[j:j+2])); H.append(mean(pp,h[j:j+2])-C[-1])
        # Z, Z_x, Z_y, Z_xy for exp(-s_x a-s_y b-s_x s_y h).
        zz=sum(raw[j:j+2]); zx=-mean(raw[j:j+2],a[j:j+2]); zy=-mean(raw[j:j+2],b[j:j+2]); zxy=mean(raw[j:j+2],[a[i]*b[i]-h[i] for i in range(j,j+2)])
        check(H[-1]==-zxy/zz+zx*zy/zz**2)
        check(cum(pp,z[j:j+2],a[j:j+2],b[j:j+2])==mean(pp,[(z[i]-M[-1])*a[i]*b[i] for i in range(j,j+2)])-A[-1]*cov(pp,z[j:j+2],b[j:j+2])-B[-1]*cov(pp,z[j:j+2],a[j:j+2]))
    D=mean(ps,[m*m for m in M]); check(D>0)
    w=[m*m/D for m in M]; check(mean(ps,w)==1)
    check(mean(ps,[x*y for x,y in zip(w,H)])==mean(p,[w[i//2]*h[i] for i in range(8)])-mean(ps,[x*y for x,y in zip(w,C)]))
    # Weighted total score Gram decomposition and zero cross with endpoint projection.
    for s,t in product(range(-2,3),repeat=2):
        endpoint=[s*x+t*y for x,y in zip(A,B)]
        residual=[s*a[i]+t*b[i]-endpoint[i//2] for i in range(8)]
        check(mean(p,[w[i//2]*endpoint[i//2]*residual[i] for i in range(8)])==0)
        check(mean(p,[w[i//2]*(s*a[i]+t*b[i])**2 for i in range(8)])==mean(ps,[w[i]*endpoint[i]**2 for i in range(4)])+mean(p,[w[i//2]*residual[i]**2 for i in range(8)]))
    # Zeta identity in the group ring, evaluated at zeta^2+zeta+1=0.
    mc=mean(ps,M); m=[x-mc for x in M]; coeff=[F(0)]*3
    for i,j,k in product(range(4),repeat=3):
        ids=(i,j,k); weight=ps[i]*ps[j]*ps[k]
        for x,y,z0 in product(range(3),repeat=3):
            coeff[(x+y+z0)%3]+=weight*m[ids[x]]*m[ids[y]]*H[ids[z0]]
    check(coeff[1]==coeff[2]); check(coeff[0]-coeff[2]==3*cov(ps,[x*x for x in m],H))
print(f'{checks} exact rational assertions PASS')
