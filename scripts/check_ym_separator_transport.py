"""TG105: exact finite conditional gluing, original face inventory and SU2 radial transport.
The numerical SU2 tests are single-link/finite-cell diagnostics, not full Wilson integration.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import exp, sqrt, pi
import numpy as np
import sympy as sp
from scipy.integrate import quad
from scipy.optimize import brentq

checks = 0
numeric = 0
# Exact finite non-Abelian two-cell control with a shared latent wall.
G=list(product((1,-1), range(4)))
def mul(x,y):
    a,i=x; b,j=y
    return (a*b*(-1 if i and j and (i==j or j!=i%3+1) else 1),i^j)
def inv(x): return (x[0] if not x[1] else -x[0],x[1])
def re(x): return x[0] if x[1]==0 else 0
I=(1,0)
def normalize(v):
    z=sum(v); return [x/z for x in v]
def cell(r,w,s):
    return [F(2)**(re(mul(inv(q),mul(r,w)))+re(mul(inv(q),s))) for q in G]
def source(r):
    raw=[]; cells=[]
    for w in G:
        a,b=cell(r[0],w,I),cell(r[1],w,(1,1))
        raw.append(F(2)**re(w)*sum(a)*sum(b)); cells.append((normalize(a),normalize(b)))
    return normalize(raw),cells

def maximal(a,b):
    c=[min(x,y) for x,y in zip(a,b)]; rest=1-sum(c)
    out=[[c[i] if i==j else F(0) for j in range(len(a))] for i in range(len(a))]
    if rest:
        for i,j in product(range(len(a)),repeat=2): out[i][j]+=(a[i]-c[i])*(b[j]-c[j])/rest
    return out

def indep(a,b): return [[x*y for y in b] for x in a]
def cost(J): return sum(J[i][j]*(1 if i==j else 4) for i,j in product(range(len(J)),repeat=2))
def assert_marg(J,a,b):
    global checks
    for i in range(len(a)):
        assert sum(J[i])==a[i] and sum(row[i] for row in J)==b[i]; checks+=2

ra=(I,(1,2)); rb=((1,1),(1,2)); wa,ca=source(ra); wb,cb=source(rb)
assert wa!=wb; checks+=1
for same_wall in (False,True):
    wall=(maximal if same_wall else indep)(wa,wb); assert_marg(wall,wa,wb)
    for match_cells in (False,True):
        total=F(0); marginal_a={}; marginal_b={}
        for i,j in product(range(len(G)),repeat=2):
            J=[(maximal if match_cells else indep)(a,b) for a,b in zip(ca[i],cb[j])]
            for k in (0,1): assert_marg(J[k],ca[i][k],cb[j][k])
            if i==j and match_cells:
                assert cost(J[1])==1; checks+=1
            total+=wall[i][j]*cost(J[0])*cost(J[1]);
            for u,v in product(range(len(G)),repeat=2):
                # Integrating the coupled right cell states recovers the full left joint law.
                marginal_a[i,u,v]=marginal_a.get((i,u,v),F(0))+wall[i][j]*sum(J[0][u])*sum(J[1][v])
                marginal_b[j,u,v]=marginal_b.get((j,u,v),F(0))+wall[i][j]*sum(row[u] for row in J[0])*sum(row[v] for row in J[1])
        for i,u,v in product(range(len(G)),repeat=3):
            assert marginal_a[i,u,v]==wa[i]*ca[i][0][u]*ca[i][1][v]; checks+=1
            assert marginal_b[i,u,v]==wb[i]*cb[i][0][u]*cb[i][1][v]; checks+=1
        if not same_wall and not match_cells: base_cost=total
        if same_wall and match_cells: glued_cost=total
print('Q8 wall match probability',float(sum(min(x,y) for x,y in zip(wa,wb))))
print('Q8 central hidden count cost independent / glued',float(base_cost),float(glued_cost))
assert glued_cost<base_cost; checks+=1
# Finite latent-wall control: if W is binary and all hidden cells copy W,
# exact coupling must leave at least TV(W,W') unmatched; cost grows with N.
for n in range(1,21):
    a=[F(3,4),F(1,4)]; b=[F(1,4),F(3,4)]; J=maximal(a,b)
    v=sum(J[i][j]*(4**n if i!=j else 1) for i,j in product(range(2),repeat=2))
    assert v==F(1,2)*(1+4**n); checks+=1

# Literal spatial P.91 planes with two temporal end walls, 3-torus x interval.
# Every face touches at most one open coarse cell, including periodic seams.
def cell_axis(x,L,planes):
    if x in planes:return None
    return max(p for p in planes if p<x)
def test_inventory(L,d,nt):
    global checks
    planes=list(range(0,L,d)); shape=(L,L,L,nt+1)
    def shift(x,i):
        y=list(x); y[i]+=1
        if i<3:y[i]%=L
        return tuple(y)
    def cell_id(edge):
        x,i=edge
        if x[3] in (0,nt) or any(x[k] in planes for k in range(3)):return None
        return tuple(cell_axis(x[k],L,planes) for k in range(3))
    for x in product(*(range(v) for v in shape)):
        for i,j in combinations(range(4),2):
            if j==3 and x[3]==nt:continue
            face=[(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)]
            c={c for e in face if (c:=cell_id(e)) is not None}
            assert len(c)<=1; checks+=1
for L,d,nt in [(5,2,3),(6,3,4),(7,4,3),(8,3,2)]:test_inventory(L,d,nt)

# Actual quaternion conditional law: s=1-Re z, density proportional to
# sqrt(s*(2-s))*exp(-t*s); integrate in the scaled polar angle for stability.
def quantile(t,u):
    scale=sqrt(max(t,1.0)); hi=min(pi*scale,30.0)
    def density(x):
        theta=x/scale
        return np.sin(theta)**2*np.exp(-2*t*np.sin(theta/2)**2)*scale**2
    Z=quad(density,0,hi,epsabs=2e-12,epsrel=2e-11)[0]
    x=brentq(lambda x:quad(density,0,x,epsabs=2e-12,epsrel=2e-11)[0]/Z-u,0,hi,xtol=1e-12)
    theta=x/scale
    return 2*np.sin(theta/2)**2,theta
for t,tp in [(0.1,0.2),(1,1.01),(1,4),(5,6),(10,100),(50,75),(100,101),(500,1000)]:
    eps=1-t/tp
    for u in [1e-6,.001,.01,.1,.25,.5,.75,.9,.99,.999,1-1e-6]:
        s,theta=quantile(t,u); ss,tt=quantile(tp,u)
        assert (t/tp)*s-2e-10<=ss<=s+2e-10; numeric+=1
        radial=2*np.sin(abs(theta-tt)/2)
        assert radial<=min(2,2*sqrt(2*eps))+2e-10; numeric+=1
        if s<=1:
            assert radial<=2*sqrt(s)*eps+2e-10; numeric+=1

# 4D contractible two-unit cell. Fixed boundary links and one anchored tree
# link; the free incidence matrix is the actual signed curl matrix.
verts=list(product(range(3),repeat=4))
def plus(x,i):return tuple(v+(k==i) for k,v in enumerate(x))
edges=[(x,i) for x in verts for i in range(4) if x[i]<2]
idx={e:i for i,e in enumerate(edges)}
faces=[]
for x in verts:
    for i,j in combinations(range(4),2):
        if x[i]<2 and x[j]<2:
            faces.append([(idx[x,i],1),(idx[plus(x,i),j],1),(idx[plus(x,j),i],-1),(idx[x,j],-1)])
C=sp.zeros(len(faces),len(edges))
for p,face in enumerate(faces):
    for e,sgn in face:C[p,e]=sgn
centre=(1,1,1,1)
star=[k for k,(x,i) in enumerate(edges) if x==centre or plus(x,i)==centre]
assert len(star)==8; checks+=1
free=star[1:]; H=C[:,free].T*C[:,free]
assert H.is_positive_definite; checks+=1
L=sp.eye(len(free))
for k in range(len(free)):
    ek=sp.eye(len(free))[:,k]; M=sp.eye(len(free))-ek*H[k,:]/H[k,k]
    assert M*M==M and M.T*H==H*M; checks+=2
    L=M*L
# H - L^T H L strictly positive on the gauge-fixed cell.
assert (H-L.T*H*L).is_positive_definite; checks+=1
hn=np.array(H,float); ln=np.array(L,float)
R=np.linalg.cholesky(hn).T
kappa=np.linalg.norm(R@ln@np.linalg.inv(R),2)
print('4D fixed-cell signed sweep H-norm contraction',kappa)
# Actual nonlinear SU2 update linearization, with identical quantile and angular noise.
def qm(a,b):
    w,x=a[0],a[1:]; W,y=b[0],b[1:]
    return np.r_[w*W-x@y,w*y+W*x+np.cross(x,y)]
def qi(a):return np.r_[a[0],-a[1:]]
def qexp(v):
    t=np.linalg.norm(v);return np.r_[np.cos(t),v*np.sinc(t/pi)]
def qlog(q):
    v=q[1:]; t=np.linalg.norm(v)
    return v*(np.arctan2(t,q[0])/t) if t else v.copy()
def staples(v,e):
    qs=[qexp(x) for x in v]; S=np.zeros(4)
    for face in faces:
        places=[k for k,(j,sgn) in enumerate(face) if j==e]
        if not places:continue
        k=places[0]; sg=face[k][1]; rest=face[k+1:]+face[:k]; R=np.array([1.,0,0,0])
        for j,s in rest:R=qm(R,qs[j] if s==1 else qi(qs[j]))
        S+=qi(R) if sg==1 else R
    return S
rng=np.random.default_rng(369105); e=free[0]; ce=np.array(C[:,e],float).ravel(); cc=np.array(C,float)
row=ce@cc; row[e]=0; row=-row/(ce@ce)
v0=rng.normal(size=(len(edges),3)); w0=rng.normal(size=v0.shape); v0[star[0]]=w0[star[0]]=0
omega=np.array([1.,2.,-1.]);omega/=np.linalg.norm(omega)
errors=[]
for delta in (.03,.015,.0075,.00375):
    beta=100/delta**2
    v=delta*v0; w=delta*w0
    def update(a):
        S=staples(a,e); t=np.linalg.norm(S); _,theta=quantile(beta*t,.6)
        return qlog(qm(S/t,np.r_[np.cos(theta),np.sin(theta)*omega]))
    diff=update(v)-update(w); linear=row@(v-w)
    error=np.linalg.norm(diff-linear); errors.append((delta,error)); numeric+=1
    assert error<30*delta**2
assert errors[-1][1]<errors[0][1]/20; numeric+=1
print('SU2 signed update error by chart size',errors)
print(f'{checks} exact assertions PASS; {numeric} numerical controls PASS')
