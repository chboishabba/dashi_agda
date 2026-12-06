import itertools as it, json
import sympy as s
from collections import Counter
from pathlib import Path
counts=Counter()
def ck(name,p):
    assert bool(p),name
    counts[name]+=1
def z(M): return M.applyfunc(s.simplify)==s.zeros(*M.shape)
T=(-1,0,1)
def tr(a): return (a+1)%3-1
# Original order AC, BC, CA, CB, CC. Transposition swaps first/third and second/fourth.
R=s.eye(5)[:,[2,3,0,1,4]]; P=(s.eye(5)+R)/2; N=s.eye(5)-P
ck('reflection_projectors',P.rank()==3 and N.rank()==2 and z(P*N) and z(P*P-P))
C=s.zeros(5); order=[4,0,1,3,2]
for i in range(5): C[order[(i+1)%5],order[i]]=1
ck('D5_relations', C**5==s.eye(5) and R*C*R==C.T)
ck('rotation_not_preserving_reflection_split',not z(P*C-C*P))
points=list(it.product(T,repeat=5)); fixed=[]; residual=Counter(); relative=[]
for a,b,c,d,e in points:
    u,v,r,t=(tr(2*(a+c)),tr(2*(b+d)),tr(2*(a-c)),tr(2*(b-d)))
    ck('T5_reflection_codec',(tr(u+r),tr(v+t),tr(u-r),tr(v-t),e)==(a,b,c,d,e))
    residual[(u,v,e)]+=1
    if (a,b)==(c,d): fixed.append((a,b,c,d,e))
    if len({a,b,c,d,e})!=1: relative.append((a,b,c,d,e))
    q=(tr(a-e),tr(b-e),tr(c-e),tr(d-e),e)
    ck('Griess_point_chart',tuple(tr(v+e) for v in q[:4])+(e,)==(a,b,c,d,e))
ck('T5_counts',len(fixed)==27 and len(relative)==240 and set(residual.values())=={9} and len(residual)==27)
ck('relative_fixed_counts',sum(x in fixed for x in relative)==24)
# exact golden-ratio source macro, two real eigenspaces
phi=(1+s.sqrt(5))/2; M=s.Matrix([[2,1],[1,1]])
ck('golden_macro',M==s.Matrix([[1,1],[0,1]])*s.Matrix([[1,0],[1,1]]))
ck('golden_eigenspaces',z(M*s.Matrix([phi,1])-phi**2*s.Matrix([phi,1])) and z(M*s.Matrix([1,-phi])-phi**-2*s.Matrix([1,-phi])))
a,b=1,0
for i in range(100):
    a,b=2*a+b,a+b
    ck('Cassini',a*a-a*b-b*b==1)
# Exact fivefold/threefold spin-two representation, 3+2 reflection split.
E0=s.ones(5)/5; E1=s.zeros(5); E2=s.zeros(5)
for i,j in it.product(range(5),repeat=2):
    E1[order[i],order[j]]=2*s.cos(2*s.pi*(i-j)/5)/5
    E2[order[i],order[j]]=2*s.cos(4*s.pi*(i-j)/5)/5
for E in [E0,E1,E2]:
    ck('golden_fourier_projectors',z(E*E-E) and z(E*R-R*E) and z(E*C-C*E))
ck('different_3_plus_2_cuts',z(E0+E1+E2-s.eye(5)) and not z(P-E0-E1) and s.simplify(s.trace(P*(E0+E1)))==2)
x=s.symbols('x'); ck('F3_C5_irreducible',s.Poly(x**4+x**3+x**2+x+1,x,modulus=3).is_irreducible)
# Four actual source diamond <111> axes, unnormalised sign reps.
axes=[s.Matrix(a) for a in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
Qs=[(a*a.T-s.eye(3))/3 for a in axes]
B=s.Matrix([[q[0,1],q[0,2],q[1,2]] for q in Qs]); A=s.Matrix.hstack(*axes).T
ck('NV_vector_frame',A.T*A==4*s.eye(3))
ck('NV_quadrupole_frame',B.T*B==s.Rational(4,9)*s.eye(3) and sum(Qs,s.zeros(3))==s.zeros(3))
for i,j in it.product(range(4),repeat=2):
    ck('NV_tensor_Gram',s.trace(Qs[i]*Qs[j])==(s.Rational(2,3) if i==j else -s.Rational(2,9)))
xx,yy,ab,ac,bc=s.symbols('xx yy ab ac bc',real=True)
U=s.Matrix([[xx,ab,ac],[ab,yy,bc],[ac,bc,-xx-yy]])
obs=s.Matrix([(a.T*U*a)[0]/3 for a in axes]); off=U-s.diag(*U.diagonal())
ck('NV_tensor_reconstruction',z(s.Rational(9,8)*sum((obs[i]*Qs[i] for i in range(4)),s.zeros(3))-off))
ck('NV_tensor_nullspace',obs.jacobian([xx,yy,ab,ac,bc]).rank()==3 and obs.jacobian([xx,yy])==s.zeros(4,2))
# Full 13 projective axes give isotropic separation by combining coordinate and body diagonals.
reps=[]
for a in it.product(T,repeat=3):
    if a!=(0,0,0) and next(t for t in a if t)!=-1: reps.append(s.Matrix(a))
J=s.Matrix([(a.T*U*a)[0]/a.dot(a) for a in reps]).jacobian([xx,yy,ab,ac,bc])
ck('PG13_tensor_observer',len(reps)==13 and J.rank()==5)
# spin-one Cartesian generators: S_n v = i n cross v (sign convention immaterial to square)
for a in axes:
    x1,y1,z1=a; K=s.Matrix([[0,-z1,y1],[z1,0,-x1],[-y1,x1,0]])
    Sn=s.I*K/s.sqrt(3); H=Sn**2
    ck('NV_spin_one_same_axis',z(H-(s.eye(3)-a*a.T/3)) and H.charpoly().as_expr().expand()==(s.Symbol('lambda')*(s.Symbol('lambda')-1)**2).expand())
# For the full signed coordinate group, diagonal and off-diagonal invariant sectors.
for perm in it.permutations(range(3)):
    for signs in it.product([-1,1],repeat=3):
        G=s.eye(3)[:,list(perm)]*s.diag(*signs)
        V=G*U*G.T
        ck('cubic_quadrupole_equivariance',z(V-s.diag(*V.diagonal())-G*off*G.T))
# Isotropic icosahedral projector map as prior geometry, physical and conjugate 3D.
def frame(t): return s.Matrix([[1,-1,0,0,t,t],[t,t,1,-1,0,0],[0,0,t,t,1,-1]])
A6=frame(phi); B6=frame(1-phi)
ck('icosahedral_orthogonal_frames',z(A6*B6.T))
# Check the Weyl-like spin-one axis label cycle fails to preserve selected NV Hamiltonian.
H=s.diag(1,0,1); c3=s.eye(3)[:,[1,2,0]]
ck('NV_label_cycle_obstruction',not z(c3*H-H*c3))
# Golden deformation of 27 shell: 8 corners fixed, 12 face diagonals become dodeca vertices.
dod=[s.Matrix(v) for v in it.product([-1,1],repeat=3)]
for a,b in it.product([-1,1],repeat=2):
    v=[0,a*phi,b/phi]
    for k in range(3): dod.append(s.Matrix(v[k:]+v[:k]))
for v in dod: ck('golden_dodeca_radius',s.simplify(v.dot(v))==3)
icos=[sg*A6[:,i] for i in range(6) for sg in [-1,1]]
faces=[]
for normal in icos:
    dots=[s.simplify(normal.dot(v)-(phi+1)) for v in dod]
    face={i for i,d in enumerate(dots) if d==0}
    ck('golden_dodeca_dual_support',len(face)==5 and all(d.is_nonpositive for d in dots))
    faces.append(face)
edges=set()
for i,j in it.combinations(range(20),2):
    common=sum(i in f and j in f for f in faces)
    if common==2: edges.add((i,j))
ck('golden_dodeca_edges',len(edges)==30 and all(sum(i in e for e in edges)==3 for i in range(20)))
for i,j in edges: ck('golden_dodeca_equal_edges',s.simplify((dod[i]-dod[j]).dot(dod[i]-dod[j])-4/phi**2)==0)
receipt={'checks':dict(counts),'total':sum(counts.values()),'status':'PASS','scope':'Exact finite reference; original source maps transcribed, no physical coupling or kernel certification.'}
Path('/mnt/data/dashi_trialectic_nv_golden_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n'); print(json.dumps(receipt,indent=2))
