"""TG178: optimal signed endpoint budget; finite controls, not a mass gap."""
from fractions import Fraction as Q
from itertools import product
import numpy as np

exact = numerical = 0

def ck(x):
    global exact
    assert x
    exact += 1

def nc(x):
    global numerical
    assert x
    numerical += 1

def corr(r, n, d):
    d %= n
    return (r**d + r**(n-d))/(1+r**n)

def coeff(q):
    x=(1-q)**2
    return [-q, x+4*q, -2*x-6*q, x+4*q, -q]

def endpoint(r, t, b, q):
    n=2*t
    c=coeff(q)
    z=[t+(k-2)*b for k in range(5)]
    v=sum(c[i]*c[j]*corr(r,n,z[i]-z[j]) for i,j in product(range(5),repeat=2))
    d=sum(c[i]*corr(r,n,z[i]) for i in range(5))
    D=corr(r,n,t-b)-2*corr(r,n,t)+corr(r,n,t+b)
    E=corr(r,n,t-2*b)-4*corr(r,n,t-b)+6*corr(r,n,t)-4*corr(r,n,t+b)+corr(r,n,t+2*b)
    ck(d==(1-q)**2*D-q*E)
    ck(v>=d*d)
    ck(E/D==(1-r**b)**2/r**b)
    return d,v

# For the two endpoint laws, reveal F first. Its innovation is binary and
# the conditional prediction of G is exactly d F; later F variance is zero.
# Optimal one-shell budget = (d1-d0+sqrt(2*(d0^2+d1^2)))/2.
for q,r0,r1,t in product([Q(2,3),Q(3,4),Q(4,5)],[Q(1,5),Q(1,4)],[Q(1,3),Q(1,2)],[6,10,16,24,40]):
    d0,v0=endpoint(r0,t,1,q); d1,v1=endpoint(r1,t,1,q)
    ck(d0<0 and d1<0)
    ck(2*(d0*d0+d1*d1)<2*(v0+v1))
    ck((d1-d0)**2<=2*(d0*d0+d1*d1))
    # Variance of G conditional on all spins can stay nonzero despite clustering.
    ck(v0>Q(1,100) and v1>Q(1,100))
    nc((float(d1-d0)+np.sqrt(float(2*(d0*d0+d1*d1))))/2 <= abs(float(d0))+abs(float(d1))+1e-13)

# Explicit original two-state periodic probability law, verify prediction, Gram,
# and trace formula independently by enumeration, including the rank-one anchor.
for r,t,q in product([Q(0),Q(1,4),Q(1,2)],[3,4],[Q(3,4),Q(4,5)]):
    n=2*t; c=coeff(q); z=[t+k-2 for k in range(5)]
    W=[]; F=[]; G=[]
    for x in product([-1,1],repeat=n):
        w=Q(1)
        for i in range(n): w*= (1+r*x[i]*x[(i+1)%n])/2
        W.append(w); F.append(x[0]); G.append(sum(c[k]*x[z[k]] for k in range(5)))
    Z=sum(W); p=[w/Z for w in W]
    C=sum(w*f*g for w,f,g in zip(p,F,G)); V=sum(w*g*g for w,g in zip(p,G))
    ck(sum(w*f for w,f in zip(p,F))==0); ck(sum(w*g for w,g in zip(p,G))==0)
    ck(C==sum(c[k]*corr(r,n,z[k]) for k in range(5)))
    for sign in [-1,1]:
        m=sum(w for w,f in zip(p,F) if f==sign)
        ck(sum(w*g for w,f,g in zip(p,F,G) if f==sign)/m==sign*C)
    ck(V>=C*C)

# Arbitrary symmetric T: min_{N>=0,N+T>=0} Tr(N H) = Tr((H^1/2 T H^1/2)_-)
# SPD H, dense indefinite T, compare optimizer to many feasible competitors.
rng=np.random.default_rng(178)
for dim in [2,3,5]:
    for trial in range(60):
        B=rng.normal(size=(dim,dim)); H=B@B.T+0.2*np.eye(dim)
        U=rng.normal(size=(dim,dim)); T=(U+U.T)/2
        ev,V=np.linalg.eigh(H); S=(V*np.sqrt(ev))@V.T; Si=(V*(1/np.sqrt(ev)))@V.T
        K=S@T@S; lam,O=np.linalg.eigh(K); X=(O*np.maximum(-lam,0))@O.T
        N=Si@X@Si; P=N+T
        nc(np.linalg.eigvalsh(N).min()>-1e-9)
        nc(np.linalg.eigvalsh(P).min()>-1e-9)
        nc(abs(np.trace(N@H)-np.maximum(-lam,0).sum())<1e-8)
        for _ in range(4):
            L=rng.normal(size=(dim,dim)); M=N+L@L.T
            nc(np.trace(M@H)>=np.trace(N@H)-1e-9)
        if dim==2:
            T2=np.array([[0,.5],[.5,0]])
            vals=np.linalg.eigvalsh(S@T2@S)
            nc(np.max(np.abs(vals-np.array([(H[0,1]-np.sqrt(H[0,0]*H[1,1]))/2,(H[0,1]+np.sqrt(H[0,0]*H[1,1]))/2])))<1e-9)

# Singular H: finite regularized certificates approach the infimum.
T=np.array([[0.,.5],[.5,0.]])
H=np.diag([1.,0.]); last=1e10
for eps in [1e-1,1e-2,1e-3,1e-4,1e-5]:
    S=np.diag(np.sqrt(np.diag(H)+eps)); Si=np.linalg.inv(S)
    lam,O=np.linalg.eigh(S@T@S); N=Si@(O*np.maximum(-lam,0))@O.T@Si
    cost=np.trace(N@H)
    nc(np.linalg.eigvalsh(N).min()>-1e-8 and np.linalg.eigvalsh(N+T).min()>-1e-8)
    nc(0<=cost<last); last=cost

# Slow physical witness: no gap follows from optimized budget.
for n in [16,32,64,128]:
    r=1-Q(1,n*n); b=n; t=4*b; q=Q(3,4)
    d,v=endpoint(r,t,b,q)
    ck(d>0)
    ck((1-r**b)**2/r**b <= Q(2,n*n))

print(f'PASS {exact} exact rational/integer assertions; {numerical} floating checks')
