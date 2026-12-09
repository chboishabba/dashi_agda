from itertools import product
from random import Random
import sympy as sp

# Independent exact set and composition checks; no JS receiver import.
def image(cols,d):
    s={(0,)*d}
    for v in cols:
        s={tuple((a+b*c)%3 for a,c in zip(t,v)) for t in s for b in (1,2)}
    return s

def brute(cols,d):
    return {tuple(sum(a*v[j] for a,v in zip(y,cols))%3 for j in range(d)) for y in product((1,2),repeat=len(cols))}

rng=Random(369108); cases=0; points=0
for d in range(1,6):
    for _ in range(60):
        cols=[tuple(rng.randrange(3) for _ in range(d)) for __ in range(rng.randrange(9))]
        assert image(cols,d)==brute(cols,d)
        points+=2**len(cols); cases+=1

# Three independently selectable symmetric boundary orbits.
relations=[]
for mask in range(8):
    orbits=[{(0,0)},{(1,1),(2,2)},{(1,2),(2,1)}]
    relations.append(set().union(*(o for i,o in enumerate(orbits) if mask>>i&1)))
triangles=0
for R,S,T in product(relations,repeat=3):
    direct={(a,b,c) for a,b,c in product(range(3),repeat=3) if (a,b) in R and (b,c) in S and (c,a) in T}
    M=lambda U:sp.Matrix(3,3,lambda i,j:int((i,j) in U))
    assert len(direct)==sp.trace(M(R)*M(S)*M(T))
    triangles+=1
for n in range(3,13):
    for twist in (False,True):
        found=any(all((y[i]+(1 if i==0 and twist else 2)*y[(i-1)%n])%3==0 for i in range(n)) for y in product((1,2),repeat=n))
        assert found != twist
I=sp.eye(2); flip=sp.Matrix([[0,1],[1,0]])
assert sp.trace(I*I*flip)==0 and all(sum(flip.row(i))==1 for i in range(2))
print(dict(local_cases=cases,original_assignments=points,triangle_relation_triples=triangles,cycle_oracles=20))
