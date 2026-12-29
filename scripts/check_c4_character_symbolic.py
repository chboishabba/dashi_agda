"""Exact public C4 normalized character identities, arbitrary symbolic vectors."""
import sympy as s
I=s.I
F=s.Matrix(4,4,lambda k,j:I**(k*j)/2)
H=F.conjugate().T
checks=0
for M in [F*H,H*F]:
 for i in range(4):
  for j in range(4):
   assert s.simplify(M[i,j]-int(i==j))==0; checks+=1
for k in range(4):
 assert F[k,0]==s.Rational(1,2); checks+=1
v=s.Matrix([s.Symbol(f'a{i}',real=True)+I*s.Symbol(f'b{i}',real=True) for i in range(4)])
for M in [H*F,F*H]:
 for a in M*v-v:
  assert s.expand(a)==0;checks+=1
print('PASS',checks,'exact symbolic identities')
