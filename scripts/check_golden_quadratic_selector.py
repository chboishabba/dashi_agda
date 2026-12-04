"""Exact finite reference for the six-line quadratic observer selector.
Prior DASHI owners: DiamondTernary111AxisBridgeExact, Trialectic369DyadicLocalComplementFactorizationExact,
GoldenRatioBalancedTernaryFRACTRANModularPathExact, IcosahedralSO3RestrictionJ0To35Exact.
Classical prior art: icosahedral equiangular lines, spherical designs, finite frame theory.
No physical Hamiltonian, material energy, or Agda kernel certification is claimed.
"""
import argparse
import json
from collections import Counter
from pathlib import Path
import sympy as s

counts = Counter()
def ck(name, condition):
    assert bool(condition), name
    counts[name] += 1

def zero(m):
    return m.applyfunc(s.simplify) == s.zeros(*m.shape)

def outer_frame(rows):
    return sum((q*q.T for q in rows), s.zeros(5))

# Orthonormal basis of Sym^2_0(R^3), with Frobenius metric.
B = [s.diag(1,-1,0)/s.sqrt(2), s.diag(1,1,-2)/s.sqrt(6)]
for i,j in [(0,1),(0,2),(1,2)]:
    b=s.zeros(3); b[i,j]=b[j,i]=1/s.sqrt(2); B.append(b)
ck('orthonormal_basis',s.Matrix(5,5,lambda i,j:s.trace(B[i]*B[j]))==s.eye(5))
def coeff(v):
    q=v*v.T/v.dot(v)-s.eye(3)/3
    return s.Matrix([s.trace(b*q) for b in B])

t=s.symbols('t', positive=True)
def axes(t):
    return [s.Matrix(v) for v in [(1,t,0),(-1,t,0),(0,1,t),(0,-1,t),(t,0,1),(t,0,-1)]]
V=axes(t); W=[coeff(v) for v in V]; F=outer_frame(W)
d=2*(1+t**4-t**2)/(1+t*t)**2
o=4*t*t/(1+t*t)**2
ck('frame_operator_formula',zero(F-s.diag(d,d,o,o,o)))
ck('constant_trace',s.simplify(2*d+3*o-4)==0)
ck('isotropy_equation',s.simplify((d-o)*(1+t*t)**2-2*(t**4-3*t*t+1))==0)
phi=(1+s.sqrt(5))/2
for v in [phi,1/phi]:
    ck('golden_isotropy',zero(F.subs(t,v)-s.Rational(4,5)*s.eye(5)))
    G=s.Matrix.hstack(*[coeff(a) for a in axes(v)])
    ck('golden_simplex_gram',zero(G.T*G-(s.Rational(4,5)*s.eye(6)-s.Rational(2,15)*s.ones(6))))
    ck('golden_reconstruction',zero(s.Rational(5,4)*G*G.T-s.eye(5)))
    for i in range(6):
        for j in range(i):
            a,b=axes(v)[i],axes(v)[j]
            ck('golden_equiangular_lines',s.simplify(a.dot(b)**2/(a.dot(a)*b.dot(b)))==s.Rational(1,5))
ck('native_face_diagonal_anisotropy',zero(F.subs(t,1)-s.diag(s.Rational(1,2),s.Rational(1,2),1,1,1)))
# Original projective strata: axes, face diagonals, NV body diagonals.
A=[coeff(s.eye(3)[:,i]) for i in range(3)]
N=[coeff(s.Matrix(v)) for v in [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]]
FA=outer_frame(A); FN=outer_frame(N)
ck('coordinate_axis_frame',FA==s.diag(1,1,0,0,0))
ck('NV_axis_frame',FN==s.diag(0,0,s.Rational(8,9),s.Rational(8,9),s.Rational(8,9)))
ck('seven_line_weighted_isotropy',FA+s.Rational(9,8)*FN==s.eye(5))
ck('thirteen_line_weighted_isotropy',zero(FA+F.subs(t,1)+s.Rational(9,16)*FN-s.Rational(3,2)*s.eye(5)))
# Native signed golden macro fixed equation for the same algebraic parameter.
M=s.Matrix([[2,1],[1,1]])
ck('golden_macro_intertwining_scalar',zero(M*s.Matrix([phi,1])-phi**2*s.Matrix([phi,1])))
ck('golden_polynomial_factor',s.expand((t*t-t-1)*(t*t+t-1)-(t**4-3*t*t+1))==0)
receipt={'status':'PASS','sympy':s.__version__,'checks':dict(counts),'total':sum(counts.values()),'optimal_min_eigenvalue':'4/5','native_min_eigenvalue':'1/2','scope':'Finite exact quadratic observer, not physical energy or kernel acceptance.'}
p=argparse.ArgumentParser(); p.add_argument('--receipt',type=Path); args=p.parse_args()
if args.receipt: args.receipt.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
