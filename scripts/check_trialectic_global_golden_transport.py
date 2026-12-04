"""Exact reference for global reflection and golden observer path.
Classical frame theory and Fibonacci prior art; DASHI chart and transport.
No kernel or physical-energy promotion.
"""
import itertools as it
from collections import Counter
from fractions import Fraction as F
import json
import sympy as s

counts=Counter()
def ck(k,p):
    assert bool(p), k
    counts[k]+=1

def tr(x): return (x+1)%3-1
def pair(a,b): return tr(2*(a+b)),tr(2*(a-b))
def enc(x):
    aa,ab,ac,ba,bb,bc,ca,cb,cc=x
    u,r=pair(ab,ba); v,z=pair(ac,ca); w,t=pair(bc,cb)
    return (aa,bb,cc,u,v,w,r,z,t)
def dec(x):
    aa,bb,cc,u,v,w,r,z,t=x
    return (aa,tr(u+r),tr(v+z),tr(u-r),bb,tr(w+t),tr(v-z),tr(w-t),cc)
def cyc(x): return tuple(x[i] for i in (4,5,3,7,8,6,1,2,0))
def transpose(x): return tuple(x[i] for i in (0,3,6,1,4,7,2,5,8))
def cchart(x):
    aa,bb,cc,u,v,w,r,z,t=x
    return bb,cc,aa,w,u,v,t,-r,-z
def rchart(x): return x[:6]+tuple(-a for a in x[6:])
for x in it.product((-1,0,1),repeat=9):
    ck('global_roundtrip',dec(enc(x))==x)
    ck('global_reverse_roundtrip',enc(dec(x))==x)
    ck('cyclic_transport',enc(cyc(x))==cchart(enc(x)))
    ck('transpose_transport',enc(transpose(x))==rchart(enc(x)))
    ck('cycle_order',cyc(cyc(cyc(x)))==x)
    ck('commuting_actions',cyc(transpose(x))==transpose(cyc(x)))
# Traceless tensor completeness: orthonormal basis, sum of squares = 5I/3.
B=[s.diag(1,-1,0)/s.sqrt(2),s.diag(1,1,-2)/s.sqrt(6)]
for i,j in ((0,1),(0,2),(1,2)):
    b=s.zeros(3); b[i,j]=b[j,i]=1/s.sqrt(2); B.append(b)
ck('quadratic_basis_square_sum',sum((b*b for b in B),s.zeros(3))==s.Rational(5,3)*s.eye(3))
x,y,z=s.symbols('x y z', real=True)
nn=s.Matrix([x,y,z]); P=nn*nn.T/nn.dot(nn); Q=P-s.eye(3)/3
ck('axis_tensor_square_identity',(Q*Q-Q/3-2*s.eye(3)/9).applyfunc(s.simplify)==s.zeros(3))
# Existing Fibonacci macro on positive pairs, exact rational observer eigenvalues.
p,q=s.symbols('p q', positive=True)
D=2*(p**4+q**4-p*p*q*q)/(p*p+q*q)**2
O=4*p*p*q*q/(p*p+q*q)**2
ck('anisotropy_norm_factor',s.factor(D-O)==2*(p*p-p*q-q*q)*(p*p+p*q-q*q)/(p*p+q*q)**2 or s.simplify(D-O-2*(p*p-p*q-q*q)*(p*p+p*q-q*q)/(p*p+q*q)**2)==0)
# Difference between successive O values is positive whenever p>q and Cassini=1.
N=2*p+q; M=p+q
num=s.factor(4*N*N*M*M*(p*p+q*q)**2-4*p*p*q*q*(N*N+M*M)**2)
ck('golden_score_gain_factor',s.simplify(num-4*(p*p-p*q-q*q)*(2*p**2-q**2)*(p**2+3*p*q+q**2)*(2*p**2+2*p*q+q**2))==0)
a,b=2,1
prev=F(0)
for _ in range(100):
    ck('source_Cassini',a*a-a*b-b*b==1)
    d=F(2*(a**4+b**4-a*a*b*b),(a*a+b*b)**2)
    o=F(4*a*a*b*b,(a*a+b*b)**2)
    ck('path_minimum',d>o and o<F(4,5))
    ck('strict_score_gain',o>prev)
    ck('exact_gap',F(4,5)-o==F(4*(a*a+a*b-b*b),5*(a*a+b*b)**2))
    prev=o; a,b=2*a+b,a+b
receipt={'status':'PASS','sympy':s.__version__,'checks':dict(counts),'total':sum(counts.values()),'scope':'Exact finite rechart and symbolic golden observer transport; no kernel or physical energy acceptance.'}
print(json.dumps(receipt,indent=2))
