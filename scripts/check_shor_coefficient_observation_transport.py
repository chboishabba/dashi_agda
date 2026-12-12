from fractions import Fraction as F
from itertools import product

def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def norm(x): return x[0]**2+x[1]**2
z=(F(0),F(0)); one=(F(1),F(0)); i=(F(0),F(1)); roots=[one,i,(-1,0),(0,-1)]
def transform(t,sign):
 return [[mul((F(1,2),0),sumc(mul(roots[(sign*k*x)%4],t[x][j]) for x in range(4))) for j in range(len(t[0]))] for k in range(4)]
def sumc(xs):
 s=z
 for x in xs:s=add(s,x)
 return s
def embed(x):return ((x[0],-x[1]),(x[1],x[0]))
def mplus(a,b):return tuple(tuple(a[i][j]+b[i][j] for j in range(2)) for i in range(2))
def mmul(a,b):return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def mt(t,sign):
 def dot(k,j):
  s=embed(z)
  for x in range(4):s=mplus(s,mmul(embed(roots[(sign*k*x)%4]),t[x][j]))
  return mmul(embed((F(1,2),0)),s)
 return [[dot(k,j) for j in range(len(t[0]))] for k in range(4)]
def map_table(t):return [[embed(x) for x in row] for row in t]
def mass(t):return [sum(map(norm,row)) for row in t]
checks=0; tables=0
for vals in product((z,one,i),repeat=4):
 for width in (1,2,3):
  t=[[vals[(k+j)%4] for j in range(width)] for k in range(4)]
  hit=next(((k,j) for k,row in enumerate(t) for j,c in enumerate(row) if c!=z),None)
  assert (hit is None)==(sum(mass(t))==0);checks+=1
  if hit is not None:assert t[hit[0]][hit[1]]!=z;checks+=1
  for sign in (-1,1):
   u=transform(t,sign)
   assert map_table(u)==mt(map_table(t),sign);checks+=1
   assert transform(u,-sign)==t;checks+=1
   assert sum(mass(u))==sum(mass(t));checks+=1
   if sum(mass(u)):
    assert sum(w/sum(mass(u)) for w in mass(u))==1;checks+=1
  tables+=1
print(f'PASS {checks} exact checks over {tables} public finite amplitude tables')
