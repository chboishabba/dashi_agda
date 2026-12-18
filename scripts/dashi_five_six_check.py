import itertools as it, json, math
from collections import Counter
from fractions import Fraction as F
import sympy as s
from pathlib import Path
checks=Counter()
def check(k,v):
    assert bool(v), k
    checks[k]+=1
T=(-1,0,1)
neg=lambda x:tuple(-a for a in x)
rep=lambda x:min(x,neg(x))
for n in (1,2,3,6,9):
    X=list(it.product(T,repeat=n)); Q={rep(x) for x in X}
    check('antipodal_count',len(Q)==(3**n+1)//2)
    check('punctured_count',len(Q-{(0,)*n})==(3**n-1)//2)
    for x in X:
        r=rep(x); sign=1 if x==r else -1
        check('signed_roundtrip',tuple(sign*v for v in r)==x)
# balanced tryte: range and distinguished values
bt={sum(x[i]*3**(2-i) for i in range(3)):x for x in it.product(T,repeat=3)}
check('tryte_bijection',set(bt)==set(range(-13,14)))
for n,x in {5:(1,-1,-1),6:(1,-1,0),9:(1,0,0),10:(1,0,1),11:(1,1,-1),12:(1,1,0),13:(1,1,1)}.items(): check('tryte_value',bt[n]==x)
check('moonshine_arithmetic',10*3**9+6*3**2==196884==54*(5*729+1))
# C6 character halfturn splits; exact cycle Laplacian
L=2*s.eye(6)-s.Matrix(6,6,lambda i,j:int((i-j)%6 in (1,5)))
R=s.Matrix(6,6,lambda i,j:int((i-j)%6==3)); I=s.eye(6)
check('C6_spectrum',L.eigenvals()=={0:1,1:2,3:2,4:1})
check('C6_even_odd',((I+R)/2).rank()==((I-R)/2).rank()==3)
check('C6_zero_even',R*s.ones(6,1)==s.ones(6,1))
check('C6_commutation',R*L==L*R)
# D4-refinement permitted counts under subgroup-invariant split choices
X=list(it.product(T,repeat=2)); nonzero={rep(x) for x in X if x!=(0,0)}
rot=lambda x:(-x[1],x[0]); mirror=lambda x:(x[0],-x[1])
allowed=set()
for k in range(5):
 for ss in it.combinations(nonzero,k):
    S=set(ss)
    if all({rep(g(x)) for x in S}==S for g in (rot,mirror)):
      allowed.add(5+k)
check('D4_refinements',allowed=={5,7,9})
# Signature counts and nonzero null vectors on signed trit carriers, with no signature tag in observations
profiles={}
for d in (4,5,6):
 for q in range(d+1):
    p=d-q; cnt=Counter(sum(x*x for x in a[:p])-sum(x*x for x in a[p:]) for a in it.product(T,repeat=d))
    check('quadratic_histogram',sum(cnt.values())==3**d)
    formula=sum(math.comb(p,k)*math.comb(q,k)*4**k for k in range(min(p,q)+1))
    check('null_count',cnt[0]==formula)
    profiles[f'{p},{q}']=cnt[0]-1
# Exact KK congruences, symbolic off-diagonal shift, positive fibre parameter
for p,q in ((3,1),(4,0),(4,1),(5,0)):
 d=p+q; g=s.diag(*([1]*p+[-1]*q)); a=s.Matrix(s.symbols(f'a0:{d}')); b=s.symbols('b',positive=True)
 B=s.eye(d+1); B[d,:d]=a.T
 G=g.row_join(s.zeros(d,1)).col_join(s.zeros(1,d).row_join(s.Matrix([[b]])))
 K=(g+b*a*a.T).row_join(b*a).col_join((b*a.T).row_join(s.Matrix([[b]])))
 check('KK_congruence',B.T*G*B==K); check('KK_invertible',B.det()==1)
# Exact local threshold, no floating approximation used in equality
k,g,P5,P6,O=s.symbols('k g P5 P6 O',positive=True)
D=k*((s.pi/3-O)**2-O**2)+g*(P5-P6)
threshold=s.pi/6+3*g*(P5-P6)/(2*s.pi*k)
check('selection_threshold',s.simplify(D-2*k*s.pi/3*(threshold-O))==0)
check('perimeter_order',s.simplify(20*s.tan(s.pi/5)-24*s.tan(s.pi/6)).is_positive)
# Topological quadratic cost: integer curvature quanta lower bound + exact configurations.
for d in range(-20,21): check('integer_curvature_bound',d*d>=abs(d))
for m in range(1,51):
 V=10*m*m+2; E=30*m*m; faces=20*m*m
 check('icosahedral_Euler',V-E+faces==2)
 check('icosahedral_degree_sum',12*5+(V-12)*6==2*E)
 check('icosahedral_curvature_minimum',12*(6-5)**2+(V-12)*(6-6)**2==12)
# Exact spin enumeration, Gibbs reversible transition at beta J = (ln 2)/2.
spin_results={}
for n in (5,6):
 X=list(it.product((-1,1),repeat=n)); defects=lambda x:sum(x[i]==x[(i+1)%n] for i in range(n))
 D={x:defects(x) for x in X}; m=min(D.values()); gs=sum(d==m for d in D.values())
 check('frustration_minimum',m==n%2); check('ground_degeneracy',gs==(2*n if n%2 else 2))
 W={x:F(1,2)**D[x] for x in X}; Z=sum(W.values()); P={}
 for x in X:
  for i in range(n):
   y=tuple(-v if j==i else v for j,v in enumerate(x)); P[x,y]=min(F(1),W[y]/W[x])/n
  P[x,x]=1-sum(P[x,y] for y in X if y!=x and (x,y) in P)
 for x in X:
  check('Gibbs_row_sum',sum(P.get((x,y),0) for y in X)==1)
  for y in X: check('Gibbs_detailed_balance',W[x]*P.get((x,y),0)==W[y]*P.get((y,x),0))
  check('Gibbs_stationarity',sum(W[y]*P.get((y,x),0) for y in X)==W[x])
 spin_results[n]={'min_defects':m,'min_energy_over_J':2*m-n,'ground_states':gs,'partition_weight':str(Z)}
# Same contraction ratio, two different fixed geometries: no selector from contraction alone.
x=s.symbols('x',real=True)
for target in (5,6):
 U=(x+target)/2
 check('contraction_countermodel',s.simplify(U.subs(x,target)-target)==0 and s.diff(U,x)==s.Rational(1,2))
receipt={'sympy':s.__version__,'checks':dict(checks),'total':sum(checks.values()),'null_nonzero_counts':profiles,'spin':spin_results,'balanced_trytes':{str(n):bt[n] for n in (5,6,9,10,11,12,13)},'D4_refinement_sizes':sorted(allowed),'scope':'Independent exact finite/symbolic regression; not Agda/Lean kernel acceptance or universal physical derivation.'}
Path(__file__).with_name('dashi_five_six_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
