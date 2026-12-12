from fractions import Fraction as F
from itertools import product
from random import Random

checks=0
rng=Random(369)
# Exact energy-coordinate Gram for positive finite shell/alias fixtures.
# z=e^(-bE) is represented rationally; this is not a Wilson spectral calculation.
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def gram(nodes,weights,n,shift=0):
    return [[sum(w*z**(i+j+shift) for z,w in zip(nodes,weights)) for j in range(n)] for i in range(n)]
def quad(M,a): return sum(a[i]*M[i][j]*a[j] for i in range(len(a)) for j in range(len(a)))
def det(M):
    A=[list(row) for row in M]; out=F(1)
    for i in range(len(A)):
        p=A[i][i]; assert p>0; out*=p
        for j in range(i+1,len(A)):
            f=A[j][i]/p
            for k in range(i+1,len(A)): A[j][k]-=f*A[i][k]
    return out
for n in range(1,9):
    for offset in range(1,8):
        nodes=[F(j+offset,2*n+2*offset+3) for j in range(1,n+1)]
        weights=[F(j+1,n+2) for j in range(n)]
        G=gram(nodes,weights,n); H=gram(nodes,weights,n,1)
        d=F(1)
        for w in weights: d*=w
        for i in range(n):
            for j in range(i+1,n): d*=(nodes[j]-nodes[i])**2
        assert det(G)==d; checks+=1
        assert det([[G[i][j]-H[i][j] for j in range(n)] for i in range(n)])==d*__import__('math').prod(1-z for z in nodes); checks+=1
        for _ in range(12):
            a=[F(rng.randint(-5,5),7) for j in range(n)]
            norm=quad(G,a); heat=quad(H,a)
            assert norm==sum(w*sum(a[j]*z**j for j in range(n))**2 for z,w in zip(nodes,weights)); checks+=1
            assert min(nodes)*norm<=heat<=max(nodes)*norm; checks+=1
            assert norm-heat>0 if any(a) else norm-heat==0; checks+=1
# Exact alias nearest-distance on a rational fundamental momentum cube.
for k in product((F(-1,2),F(-1,4),F(0),F(1,4),F(1,2)),repeat=3):
    base=dot(k,k)
    for alias in product((-1,0,1),repeat=3):
        shifted=[x+y for x,y in zip(k,alias)]
        assert dot(shifted,shifted)>=base; checks+=1
# Fixed finite support can be gapless in the limit of filtering degrees.
# On rational z nodes approaching 1, a positive measure has norm ratios tending to 1.
for n in range(1,15):
    z=[F(1)-F(1,2**j) for j in range(1,n+2)]
    w=[F(1,2**j) for j in range(1,n+2)]
    for m in (0,1,4,16,64):
        A=sum(a*x**(2*m) for a,x in zip(w,z)); B=sum(a*x**(2*m+1) for a,x in zip(w,z)); C=sum(a*x**(2*m+2) for a,x in zip(w,z))
        assert B*B<=A*C; checks+=1
        assert min(z)*A<=B<=max(z)*A; checks+=1
print(f'PASS {checks} exact rational/integer controls')
