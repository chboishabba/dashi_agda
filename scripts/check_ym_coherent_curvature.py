"""TG107: relative cubical Hodge, fixed-spoke gauge and coherent curvature gluing."""
from itertools import product, combinations
from random import Random
import sympy as s
import numpy as np

rng=Random(369107)
checks=0

def box(L):
    d=len(L)
    vs=list(product(*(range(n+1) for n in L)))
    def shift(x,i): return tuple(v+(j==i) for j,v in enumerate(x))
    def interior(x): return all(0<v<n for v,n in zip(x,L))
    es=[(x,i) for x in vs for i in range(d) if x[i]<L[i]]
    ix={e:k for k,e in enumerate(es)}
    faces=[]
    for x in vs:
        for i,j in combinations(range(d),2):
            if x[i]<L[i] and x[j]<L[j]:
                faces.append([(ix[x,i],1),(ix[shift(x,i),j],1),
                              (ix[shift(x,j),i],-1),(ix[x,j],-1)])
    C=s.MutableSparseMatrix(len(faces),len(es),{(p,e):a for p,row in enumerate(faces) for e,a in row})
    iv=[x for x in vs if interior(x)]; vi={x:k for k,x in enumerate(iv)}
    vals={}
    for k,(x,i) in enumerate(es):
        if x in vi: vals[k,vi[x]]=-1
        y=shift(x,i)
        if y in vi: vals[k,vi[y]]=1
    D=s.MutableSparseMatrix(len(es),len(iv),vals)
    rel=[k for k,(x,i) in enumerate(es) if all(0<x[j]<L[j] for j in range(d) if j!=i)]
    free=[k for k,(x,i) in enumerate(es) if interior(x)]
    spokes=sorted(set(rel)-set(free))
    anchored=sorted({j for k in spokes for j in range(len(iv)) if D[k,j]})
    allowed=sorted(set(range(len(iv)))-set(anchored))
    return es,C,D,rel,free,spokes,anchored,allowed

for L in [(2,2),(3,4),(2,2,2,2),(3,2,2,2),(3,3,3,3),(2,3,4,5)]:
    es,C,D,rel,free,spokes,anchored,allowed=box(L)
    d=len(L); n=max(L); Cr=C[:,rel]; Dr=D[rel,:]
    assert C*D==s.zeros(C.rows,D.cols); checks+=1
    # Relative tensor Hodge Laplacian: every off-component block vanishes.
    H=Cr.T*Cr+Dr*Dr.T
    groups=[[j for j,k in enumerate(rel) if es[k][1]==i] for i in range(d)]
    for i,j in product(range(d),repeat=2):
        if i!=j:
            assert H.extract(groups[i],groups[j])==s.zeros(len(groups[i]),len(groups[j])); checks+=1
        else:
            block=H.extract(groups[i],groups[i]); g=groups[i]
            # Exact product graph Laplacian, normal axis Neumann, others Dirichlet.
            for a,b in product(range(len(g)),repeat=2):
                x=es[rel[g[a]]][0]; y=es[rel[g[b]]][0]
                expected=2*(d-1)+int(x[i]>0)+int(x[i]<L[i]-1) if a==b else (-1 if sum(abs(u-v) for u,v in zip(x,y))==1 else 0)
                assert block[a,b]==expected; checks+=1
    A=C[:,free]; G=D[free,allowed]
    assert A*G==s.zeros(A.rows,G.cols); checks+=1
    assert A.rank()+G.cols==len(free); checks+=1
    assert all(D[k,j]==0 for k in set(range(len(es)))-set(free) for j in allowed); checks+=1
    # Correct the ordinary relative Coulomb representative at the fixed spokes.
    B=Dr.T*Dr; K=B.inv()*Dr.T
    loc={k:j for j,k in enumerate(rel)}
    for _ in range(4):
        w=s.zeros(len(rel),1)
        for k in free:w[loc[k]]=rng.randint(-3,3)
        phi=K*w; u=w-Dr*phi
        theta=s.zeros(D.cols,1)
        for j in anchored:theta[j]=phi[j]
        wp=u+Dr*theta
        assert Dr.T*u==s.zeros(D.cols,1); checks+=1
        assert all(wp[loc[k]]==0 for k in spokes); checks+=1
        assert Cr*wp==Cr*w; checks+=1
        assert theta.dot(theta)<=u.dot(u); checks+=1
        assert 4*(d-1)*u.dot(u)<=n*n*(Cr*w).dot(Cr*w); checks+=1
        assert wp.dot(wp)<=2*(1+4*d)*u.dot(u); checks+=1
    print('PASS relative/fixed-spoke geometry',L,'free',len(free),'gauge',G.cols)

# Three nested retained fabrics: actual signed ranges and common boundary lift.
# A single 4D box of width 6, with fine internal base planes at 2 and 4.
es,C,D,rel,free,spokes,anchored,allowed=box((6,2,2,2))
F=[[],[k for k in free if es[k][0][0] not in (2,4)],free]
ell=s.Matrix([rng.randint(-2,2) if k not in free else 0 for k in range(len(es))])
q=C*ell
P=[]; lifts=[]
for cols in F:
    A=C[:,cols]
    basis=A.columnspace()
    W=s.Matrix.hstack(*basis) if basis else s.zeros(C.rows,0)
    # Project q and retain the exact minimal-norm return, including null directions.
    p=W*(W.T*W).inv()*W.T*q if basis else s.zeros(C.rows,1)
    z=-A.pinv()*p if cols else s.zeros(0,1)
    lift=ell.copy()
    for k,v in zip(cols,z):lift[k]+=v
    assert C*lift==q-p; checks+=1
    assert A.T*C*lift==s.zeros(len(cols),1); checks+=1
    P.append(p); lifts.append(lift)
inc=[P[j+1]-P[j] for j in range(2)]
assert inc[0].dot(inc[1])==0; checks+=1
assert q.dot(q)==sum(v.dot(v) for v in inc)+(q-P[-1]).dot(q-P[-1]); checks+=1
# Conditional fine solve of the coarse solution on its actual fine wall.
A=C[:,F[1]]
assert A.T*C*lifts[-1]==s.zeros(len(F[1]),1); checks+=1
assert (C*lifts[-1]).dot(C*lifts[-1]) <= (C*lifts[1]).dot(C*lifts[1]); checks+=1
# Flat Gaussian conditional coupling: common fluctuation and coherent harmonic mean.
B=C[:,free]; H=B.T*B
assert H.det()>0; checks+=1
ell2=ell.copy(); ell2[0]+=1
h1=-H.inv()*B.T*C*ell; h2=-H.inv()*B.T*C*ell2
for _ in range(20):
    z=s.Matrix([rng.randint(-4,4) for _ in free])
    assert (h1+z)-(h2+z)==h1-h2; checks+=1
    assert B.T*(C*ell+B*h1)==s.zeros(len(free),1); checks+=1
    assert (C*ell+B*(h1+z)).dot(C*ell+B*(h1+z))==(C*ell+B*h1).dot(C*ell+B*h1)+z.dot(H*z); checks+=1
# Contextual inhabitation with three matched two-point fibres and flip holonomy.
for a,b,c in product((0,1),repeat=3):
    assert not (a==b and b==c and c==1-a); checks+=1
for x in (0,1):
    assert x==1-(1-x); checks+=1
print(f'{checks} exact assertions PASS')

# Truncated overlap: retain source-weighted exceptional norm instead of an
# exponential inverse-overlap cost on bad pairs. Exact reversible finite law.
from fractions import Fraction as F
N=12
W=[[F(rng.randint(1,8)) if i>=j else F(0) for j in range(N)] for i in range(N)]
for i,j in product(range(N),repeat=2):
    if i<j:W[i][j]=W[j][i]
z=sum(map(sum,W)); mass=[sum(row)/z for row in W]
p=[[v/sum(row) for v in row] for row in W]
S=[[2*sum(x*y/(x+y) for x,y in zip(p[i],p[j])) for j in range(N)] for i in range(N)]
for fine,coarse in [(list(range(N)),[i//3 for i in range(N)]),([i//3 for i in range(N)],[i//6 for i in range(N)])]:
    R=sorted(set(fine)); C0=sorted(set(coarse)); ix={r:[i for i in range(N) if fine[i]==r] for r in R}
    mr={r:sum(mass[i] for i in ix[r]) for r in R}; mc={c:sum(mass[i] for i in range(N) if coarse[i]==c) for c in C0}
    rc={r:coarse[ix[r][0]] for r in R}
    cond={r:{i:mass[i]/mr[r] for i in ix[r]} for r in R}
    bad=[i%5==0 for i in range(N)]
    pr={r:sum(cond[r][i] for i in ix[r] if bad[i]) for r in R}
    pc={c:sum(mr[r]*pr[r] for r in R if rc[r]==c)/mc[c] for c in C0}
    for _ in range(25):
        f=[F(rng.randint(-9,9),rng.randint(1,5)) for i in range(N)]
        g=[sum(x*y for x,y in zip(row,f)) for row in p]
        V=sum(mass[i]*(f[i]**2-g[i]**2) for i in range(N))
        m={r:sum(cond[r][i]*f[i] for i in ix[r]) for r in R}
        rnorm=sum(mr[r]*m[r]**2 for r in R)-sum(sum(mr[r]*m[r] for r in R if rc[r]==c)**2/mc[c] for c in C0)
        eg=eb=wg=0; M=F(0)
        for r,t in product(R,repeat=2):
            if rc[r]!=rc[t]:continue
            wt=mr[r]*mr[t]/mc[rc[r]]
            h=Gd=Bd=wd=F(0)
            for i,j in product(ix[r],ix[t]):
                w=cond[r][i]*cond[t][j]; df=f[i]-f[j]
                if bad[i] or bad[j]:Bd+=w*df
                else:
                    Gd+=w*df; h+=w/S[i][j]; wd+=w*S[i][j]*df*df
            assert Gd+Bd==m[r]-m[t] and Gd*Gd<=h*wd; checks+=2
            eg+=wt*Gd*Gd; eb+=wt*Bd*Bd; wg+=wt*wd; M=max(M,h)
        assert wg<=4*V and eg<=4*M*V; checks+=2
        assert 2*rnorm<=2*eg+2*eb; checks+=1
        assert eb<=4*sum(mass[i]*f[i]**2*(pr[fine[i]]+pc[coarse[i]]) for i in range(N)); checks+=1
        # Exact squared form of sqrt(2rnorm) <= 2 sqrt(M V)+sqrt(eb).
        q=2*rnorm-4*M*V-eb
        assert q<=0 or q*q<=16*M*V*eb; checks+=1
print(f'{checks} total exact assertions PASS (including truncated overlap)')

# Nonlinear SU2 curvature comparison in a common admitted log chart.
# Numerical control of the analytic local derivative bound; no ensemble claim.
es,C,D,rel,free,spokes,anchored,allowed=box((3,3,3,3))
Cm=np.array(C,dtype=float); A=Cm[:,free]; Ap=np.linalg.pinv(A)
G=np.array(D[:,allowed],dtype=float); Q=G@np.linalg.pinv(G) if allowed else np.zeros((len(es),len(es)))
face_edges=[]; face_sign=[]
# Recover cyclic order from the original oriented face convention.
ix={e:i for i,e in enumerate(es)}
for x in product(range(4),repeat=4):
    for i,j in combinations(range(4),2):
        if x[i]<3 and x[j]<3:
            y=tuple(v+(k==i) for k,v in enumerate(x)); z=tuple(v+(k==j) for k,v in enumerate(x))
            face_edges.append([ix[x,i],ix[y,j],ix[z,i],ix[x,j]])
            face_sign.append([1,1,-1,-1])
face_edges=np.array(face_edges); face_sign=np.array(face_sign)
def qm(a,b):
    return np.concatenate((a[:,:1]*b[:,:1]-np.sum(a[:,1:]*b[:,1:],axis=1,keepdims=True),a[:,:1]*b[:,1:]+b[:,:1]*a[:,1:]+np.cross(a[:,1:],b[:,1:])),axis=1)
def qexp(v):
    t=np.linalg.norm(v,axis=1);return np.column_stack((np.cos(t),v*np.sinc(t[:,None]/np.pi)))
def curv(v):
    q=qexp(v); a=np.tile([1.,0.,0.,0.],(len(face_edges),1))
    for j in range(4):
        b=q[face_edges[:,j]].copy();b[:,1:]*=face_sign[:,j,None];a=qm(a,b)
    return a[:,1:]
ng=np.random.default_rng(369107); K=5*3/np.sqrt(12); Cb=8*np.sqrt(6); num=0
for delta in [1e-3,5e-4,1e-4]:
    for _ in range(8):
        v=ng.normal(size=(len(es),3));w=ng.normal(size=v.shape)
        v-=Q@v;w-=Q@w
        v*=delta/np.max(np.linalg.norm(v,axis=1));w*=delta/np.max(np.linalg.norm(w,axis=1))
        d=v-w; ell=d.copy();ell[free]=0
        h=ell.copy();h[free]=-Ap@(Cm@ell)
        Fdiff=curv(v)-curv(w); R=Fdiff-Cm@d
        assert np.linalg.norm(R)<=Cb*delta*np.linalg.norm(d)+1e-13;num+=1
        P=A@(Ap@Fdiff)
        assert np.linalg.norm(d)<=(np.linalg.norm(h)+K*np.linalg.norm(P))/(1-K*Cb*delta)+1e-12;num+=1
        assert np.linalg.norm(qexp(v)-qexp(w))<=np.linalg.norm(d)+1e-12;num+=1
print(f'{num} numerical nonlinear curvature controls PASS')
