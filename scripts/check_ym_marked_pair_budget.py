"""TG148 exact rational paired-law controls; no continuum Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def budget(a, b, base, marks):
    # p,q are normalized squared amplitudes, n their normalized geometric mean.
    P = sum(w*x*x for w,x in zip(base,a))
    Q = sum(w*y*y for w,y in zip(base,b))
    M = sum(w*x*y for w,x,y in zip(base,a,b))
    p = [F(w*x*x,P) for w,x in zip(base,a)]
    q = [F(w*y*y,Q) for w,y in zip(base,b)]
    n = [F(w*x*y,M) for w,x,y in zip(base,a,b)]
    mu = [(x+y)/2 for x,y in zip(p,q)]
    t = [(x-y)/(x+y) for x,y in zip(p,q)]
    d = [1-z/w for z,w in zip(n,mu)]
    H2 = F(M*M,P*Q)
    E = lambda x: sum(w*z for w,z in zip(mu,x))
    check(E(t)==E(d)==0)
    for ti,di in zip(t,d):
        check(ti*ti+H2*(1-di)**2==1)
    check(E([x*x for x in t])+H2*E([x*x for x in d])==1-H2)
    for h in marks:
        c=E(h)
        odd=sum((x-y)*z/2 for x,y,z in zip(p,q,h))
        even=c-sum(x*z for x,z in zip(n,h))
        check(odd==E([z*x for z,x in zip(h,t)]))
        check(even==E([z*x for z,x in zip(h,d)]))
        check(odd**2+H2*even**2<=(1-H2)*E([(z-c)**2 for z in h]))
    return H2,E([x*x for x in t])

# Original two-square shared-edge Z2 model: complete middle-slice enumeration.
faces=((0,1,2,3),(3,4,5,6),(0,1,2,4,5,6))
states=list(product((-1,1),repeat=7))
marks0=[tuple(prod(z[i] for i in f) for f in faces) for z in states]
marks=[[sum(a*b for a,b in zip(c,h)) for h in marks0]
       for c in product(range(-1,2),repeat=3)]
base=[2**sum(t==1 for t in h[:2]) for h in marks0]
for i in range(16):
    x,y=states[(13*i+2)%128],states[(37*i+9)%128]
    a=[3**sum(t==u for t,u in zip(x,z)) for z in states]
    b=[3**sum(t==u for t,u in zip(y,z)) for z in states]
    budget(a,b,base,marks)

# Outer pin integration on the same closing arc, symmetric positive transfers.
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def power(A,n):
    R=[[int(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(n): R=mm(R,A)
    return R

for s,l,r in product((1,2,4),range(1,4),range(1,4)):
    # Positive definite, entrywise strictly positive K.
    K=[[s+4,1,2],[1,s+5,1],[2,1,s+6]]
    L=l+r+2
    U,W,C=power(K,l),power(K,r),power(K,L)
    R=power(K,2*L-2)
    pins=list(product(range(3),repeat=2))
    for x,y in product(range(3),repeat=2):
        p=[C[i][j]*U[i][x]*W[y][j] for i,j in pins]
        q=[C[i][j]*U[i][y]*W[x][j] for i,j in pins]
        check(sum(p)==sum(q)==R[x][y])
        T=sum(F((u-v)**2,u+v) for u,v in zip(p,q))/(2*R[x][y])
        # Hellinger lower via rational min; tau budget and weighted velocity.
        check(0<=T<=1)
        check(T<=1-F(sum(min(u,v) for u,v in zip(p,q)),R[x][y])**2)
        if x==y: check(T==0)
print(f'{checks} exact rational assertions PASS')
