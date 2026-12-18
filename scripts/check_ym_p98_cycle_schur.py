import sympy as s
from itertools import combinations
from random import Random

rng = Random(98)
checks = 0
# Oriented multigraphs, including the literal eight-arm root star.
for n, edges in [(2, [(0, 1)]*6), (8, [(i,j) for i,j in combinations(range(8),2) if i//2 != j//2])]:
    m = len(edges)
    B = s.zeros(m,n-1)
    for e,(i,j) in enumerate(edges):
        if i: B[e,i-1] = -1
        if j: B[e,j-1] = 1
    _, tree = B.T.rref()
    other = [i for i in range(m) if i not in tree]
    C = s.zeros(m,len(other))
    Bt = B[list(tree),:]
    for k,e in enumerate(other):
        C[e,k] = 1
        z = -Bt.T.inv()*B[e,:].T
        for l,i in enumerate(tree): C[i,k] = z[l]
    W = (C.T*C).inv()
    P = s.eye(m)-B*(B.T*B).inv()*B.T
    for expr in (B.T*C, P-C*W*C.T, P*P-P, P*B):
        assert expr == s.zeros(*expr.shape)
        checks += 1
    assert s.trace(P) == m-n+1
    checks += 1
    for _ in range(50):
        z=s.Matrix([rng.randrange(-9,10) for _ in edges])
        u=-(B.T*B).inv()*B.T*z
        v=z+B*u
        assert (v.T*v)[0] == (z.T*P*z)[0] == ((C.T*z).T*W*(C.T*z))[0]
        checks+=1
    if n==2:
        assert W == s.eye(5)-s.ones(5)/6
        checks+=1
    else:
        assert m == 24 and len(other)==17
        checks+=1
    print(f'{n} vertices, {m} edges, cycle rank {len(other)}, exact Schur verified')
print(f'{checks} exact checks PASS')
