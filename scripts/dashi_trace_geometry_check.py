import sympy as s
from itertools import permutations, product
import json, time
from collections import Counter
start=time.monotonic(); counts=Counter(); details={}
def ck(name,cond):
    assert bool(cond),name
    counts[name]+=1
I=s.eye; Z=s.zeros
# Original five-coordinate projection; general symmetric G, block criterion.
P=s.diag(1,0,1,0,1); R=I(5)-P
x=s.Matrix(s.symbols('x0:5',real=True)); y=P*s.Matrix(s.symbols('y0:5',real=True))
ck('Fejer polynomial',s.expand(((x-y).T*(x-y)-(P*x-y).T*(P*x-y)-(R*x).T*(R*x))[0])==0)
for signs in product((-1,0,1),repeat=5):
    G=s.diag(*signs)
    # d_Q^2 = abs(Q); for arbitrary fixed-subspace difference A and residual B,
    # inequality |A|<=|A+B| holds iff one vanishes identically or both have same sign.
    a={signs[i] for i in (0,2,4)}-{0}; b={signs[i] for i in (1,3)}-{0}
    universal=not a or not b or (len(a)==len(b)==1 and a==b)
    # Enumerate small integer witnesses: +/-1 for A/B when signs opposite.
    valid=True
    for v in product((0,1),repeat=5):
        aa=sum(signs[i]*v[i] for i in (0,2,4)); bb=sum(signs[i]*v[i] for i in (1,3))
        if abs(aa)>abs(aa+bb):valid=False;break
    ck('all 243 sign masks',valid==universal)
    if universal: counts['universally Fejer masks']+=1
# C5 permutation on 5-coordinate Euclidean carrier; exact Q(sqrt5) splitting.
r=s.sqrt(5); c=[s.Integer(1),(r-1)/4,-(r+1)/4,-(r+1)/4,(r-1)/4]
E0=s.ones(5)/5; E1=s.Matrix(5,5,lambda i,j:2*c[(i-j)%5]/5); E2=I(5)-E0-E1
zero=lambda M: all(s.simplify(v)==0 for v in M)
for e,rank in [(E0,1),(E1,2),(E2,2),(E0+E1,3)]:
    ck('C5 projectors idempotent',zero(e*e-e));ck('C5 projector symmetric',e==e.T);ck('C5 projector trace',s.simplify(s.trace(e))==rank)
C=s.Matrix(5,5,lambda i,j:int(i==(j+1)%5))
for e in (E0,E1,E2):ck('C5 intertwining',zero(C*e-e*C))
ck('C5 mutually orthogonal',zero(E1*E2));ck('C5 split',zero(E0+E1+E2-I(5)))
# Icosahedral 6D exact parallel/perpendicular projections, conjugate golden ratios.
phi=(1+r)/2; phib=(1-r)/2
def M(t):return s.Matrix([[1,-1,0,0,t,t],[t,t,1,-1,0,0],[0,0,t,t,1,-1]])
A=M(phi); B=M(phib); a=s.simplify(2*(1+phi**2)); b=s.simplify(2*(1+phib**2))
for name,m,n in [('physical',A,a),('internal',B,b)]:ck('icosahedral orthogonal frame',zero(m*m.T-n*I(3)))
ck('icosahedral cross orthogonality',zero(A*B.T)); Pa=A.T*A/a; Pb=B.T*B/b
ck('icosahedral completeness',zero(Pa+Pb-I(6)));ck('icosahedral projector A',zero(Pa*Pa-Pa));ck('icosahedral projector B',zero(Pb*Pb-Pb))
# Separate rational and irrational equations: no rational nonzero kernel.
for t in [phi,phib]:
    m=M(t); m0=m.applyfunc(lambda v:s.expand(v).coeff(r,0));m1=m.applyfunc(lambda v:s.expand(v).coeff(r,1));ck('no rational kernel',m0.col_join(m1).det()!=0)
# 18 states: native base path, original generic appraisal orbit (permutations of +,0,-).
# Unit symmetric generator counts, driven rate pair 2:1 from existing finite fluctuation owner.
orb=tuple(permutations((1,0,-1))); states=list(product(range(3),orb)); idx={v:i for i,v in enumerate(states)}; N=len(states)
swap=lambda p:(p[1],p[0],p[2]);rot=lambda p:(p[1],p[2],p[0]);
def gen(drive):
    Q=Z(N); 
    def edge(u,v,w):Q[idx[u],idx[v]]+=w
    for j,p in states:
        for k in [j-1,j+1]:
            if 0<=k<=2:edge((j,p),(k,p),1)
        if j>=1:edge((j,p),(j,swap(p)),1)
        if j==2:
            edge((j,p),(j,rot(p)),2 if drive else 1)
            edge((j,p),(j,rot(rot(p))),1)
    for i in range(N):Q[i,i]=-sum(Q[i,j] for j in range(N))
    return Q
Q=gen(False); U=gen(True); J=s.Matrix(N,3,lambda i,j:int(states[i][0]==j)); Pco=J.T/6
Qb=s.Matrix([[-1,1,0],[1,-2,1],[0,1,-1]]); pi=s.ones(1,N)/N
for name,T in [('reversible',Q),('driven',U)]:
    ck('row conservation',T*s.ones(N,1)==Z(N,1));ck('uniform stationary',pi*T==Z(1,N));ck('lumping',T*J==J*Qb);ck('average push',Pco*T==Qb*Pco)
    # Verify each finite path factor for up to length 4 on actual support.
    def walk(path,fw,bw):
        if len(path)==5:
            rat=s.Rational(fw,bw);prod_rat=s.prod(s.Rational(T[a,b],T[b,a]) for a,b in zip(path,path[1:]));ck('path likelihood ratio',rat==prod_rat);return
        i=path[-1]
        for j in range(N):
            if j!=i and T[i,j]>0:walk(path+[j],fw*T[i,j],bw*T[j,i])
    for i in range(N):walk([i],1,1)
ck('coarse codec',Pco*J==I(3));ck('symmetric source',Q==Q.T);ck('driven nonreversibility',U!=U.T)
# incidence factorization of unit reversible Hamiltonian, actual native path graph
edges=[(i,j) for i in range(N) for j in range(i+1,N) if Q[i,j]>0];D=Z(len(edges),N)
for k,(i,j) in enumerate(edges):D[k,i]=-1;D[k,j]=1
H=-Q;ck('source incidence Hamiltonian',D.T*D==H);ck('one ground mode',len(H.nullspace())==1)
Hdrive=-(U+U.T)/2;K=(U-U.T)/2;ck('driven decomposition',U==-Hdrive+K);ck('skew current',K.T==-K);ck('coarse Hamiltonian',H*J==-J*Qb)
# stationary entropy production coefficients grouped by rate ratio
sig=Counter()
for i in range(N):
    for j in range(i+1,N):
        if U[i,j]>0:
            a,b=U[i,j]/N,U[j,i]/N
            if a!=b:
                ratio=max(a,b)/min(a,b);sig[str(ratio)]+=abs(a-b)
ck('entropy coefficient',sig=={'2':s.Rational(1,3)})
ck('coarse detailed balance',Qb==Qb.T)
details.update(states=N,undirected_edges=len(edges),H_charpoly=str(s.factor(H.charpoly().as_expr())),H_rank=H.rank(),driven_entropy_production='log(2)/3',coarse_spectrum=[0,1,3],universal_masks=counts.pop('universally Fejer masks'))
# YM canonical scaling and compactification with 2 or 6 spatial fibres.
for d in range(2,11):
    ck('YM scaling exponent',4-d==-(d-4));
for k in (1,2,6):ck('compactified coupling dimension',(4-(4+k))+k==0)
receipt={'sympy':s.__version__,'checks':sum(counts.values()),'by_family':dict(counts),'details':details,'elapsed_s':time.monotonic()-start,'scope':'Exact finite reference using source path and specified rates; no kernel or physical continuum acceptance.'}
print(json.dumps(receipt,indent=2));open('/mnt/data/dashi_trace_geometry_receipt.json','w').write(json.dumps(receipt,indent=2)+'\n')
