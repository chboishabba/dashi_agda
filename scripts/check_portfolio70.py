from itertools import product
from fractions import Fraction as F
from random import Random
from math import factorial
from collections import Counter
r=Random(70); counts=Counter()
def dot(a,b): return sum(x*y for x,y in zip(a,b))%3
def mv(A,x): return tuple(dot(a,x) for a in A)
def rk(A,n):
    A=[list(a) for a in A]; i=0
    for j in range(n):
        k=next((k for k in range(i,len(A)) if A[k][j]%3),None)
        if k is None: continue
        A[i],A[k]=A[k],A[i]; A[i]=[(v*A[i][j])%3 for v in A[i]]
        for k in range(len(A)):
            if k!=i: A[k]=[(v-A[k][j]*u)%3 for v,u in zip(A[k],A[i])]
        i+=1
    return i

def solve(A,b):
    n=len(A); M=[list(a)+[v] for a,v in zip(A,b)]
    for i in range(n):
        k=next(k for k in range(i,n) if M[k][i]%3); M[i],M[k]=M[k],M[i]; M[i]=[(v*M[i][i])%3 for v in M[i]]
        for k in range(n):
            if k!=i:M[k]=[(v-M[k][i]*u)%3 for v,u in zip(M[k],M[i])]
    return tuple(a[-1] for a in M)
for _ in range(300):
    n=r.randrange(1,5); Q=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):Q[i][j]=Q[j][i]=r.randrange(3)
    b=tuple(r.randrange(3) for _ in range(n)); X=list(product(range(3),repeat=n))
    q=lambda x:(dot(x,mv(Q,x))+dot(b,x))%3
    H={h for h in X if not any(mv(Q,h)) and dot(b,h)==0}
    actual={h for h in X if all(q(tuple((a+c)%3 for a,c in zip(x,h)))==q(x) for x in X)}
    assert H==actual; counts['quadratic_radical']+=1
# Boolean section of a literal affine injection, using a basis of its coordinate forms.
for _ in range(300):
    n=r.randrange(1,6); blocks=[i//2 for i in range(n)]; A=[]
    for i in range(n):A.append(tuple(int(j==i) for j in range(n)))
    for i in range(r.randrange(1,9)):
        b=r.choice(blocks); A.append(tuple(r.randrange(3) if blocks[j]==b else 0 for j in range(n)))
    r.shuffle(A); p=[r.randrange(3) for a in A]; B=[]
    for a in A:
        if rk(B+[a],n)>len(B):B.append(a)
    assert len(B)==n
    Bt=list(zip(*B)); C=[solve(Bt,a) for a in A]; parent=list(range(n))
    def root(i):
        while parent[i]!=i:i=parent[i]
        return i
    for c in C:
        I=[i for i,v in enumerate(c) if v]
        for i in I[1:]:parent[root(i)]=root(I[0])
    groups=[[i for i in range(n) if root(i)==j] for j in range(n) if root(j)==j]
    ok=lambda t:all((a+dot(c,t))%3!=2 for a,c in zip(p,A))
    count=1; z=[0]*n
    if any(a==2 and not any(c) for a,c in zip(p,C)):count=0
    for I in groups:
        rows=[(a,c) for a,c in zip(p,C) if any(c[i] for i in I)]
        good=[v for v in product(range(3),repeat=len(I)) if all((a+sum(c[i]*x for i,x in zip(I,v)))%3!=2 for a,c in rows)]
        count*=len(good)
        if good:
            for i,x in zip(I,good[0]):z[i]=x
    assert count==sum(ok(t) for t in product(range(3),repeat=n))
    if count:assert ok(solve(B,z));counts['boolean_witnesses']+=1
    counts['boolean_factor']+=1
for _ in range(400):
    w=[F(r.randrange(8),3) for i in range(8)]; f=[F(r.randrange(11),10) for i in w]
    J=sum(a*b*(1-b) for a,b in zip(w,f)); prev=None
    for s in (8,4,2,1):
        M=gap=0
        for i in range(0,8,s):
            W=w[i:i+s];Y=f[i:i+s];mass=sum(W)
            if mass:
                y=sum(a*b for a,b in zip(W,Y))/mass;M+=mass*y*(1-y);gap+=sum(a*(b-y)**2 for a,b in zip(W,Y))
        assert M-J==gap and gap>=0
        if prev is not None:assert M<=prev
        prev=M
    assert prev==J;counts['weighted_sign']+=1
for _ in range(300):
    K=[[F(0) for j in range(4)] for i in range(4)]
    for i in range(4):
        for j in range(i+1,4):K[i][j]=K[j][i]=F(r.randrange(1,10),40)
    for i in range(4):K[i][i]=1-sum(K[i])
    z=[[sum(K[i][2*b:2*b+2]) for b in range(2)] for i in range(4)]
    D=[[z[i][b]-(z[2*(i//2)][b]+z[2*(i//2)+1][b])/2 for b in range(2)] for i in range(4)]
    eps2=sum(d*d for row in D for d in row)/2
    g=[F(r.randrange(-9,10),3) for b in range(2)];h=[F(r.randrange(-9,10),3) for i in range(2)];v=[h[0],-h[0],h[1],-h[1]]
    cross=sum(v[i]*sum(D[i][b]*g[b] for b in range(2)) for i in range(4))/4
    assert cross**2<=eps2*(sum(x*x for x in g)/2)*(sum(x*x for x in v)/4);counts['weighted_commutator']+=1
# Matrix inversion in a noncommutative 2x2 formal Taylor ring.
def ma(a,b):return tuple(x+y for x,y in zip(a,b))
def mm(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
def sc(a,s):return tuple(s*x for x in a)
def norm(a):return max(abs(a[0])+abs(a[1]),abs(a[2])+abs(a[3]))
I=(F(1),F(0),F(0),F(1)); Z=sc(I,0)
for _ in range(200):
    delta=F(r.randrange(1,4));A=F(r.randrange(1,5));C=F(r.randrange(1,4));D=C*(1+2*A/delta)
    H=[sc(I,delta)]
    for j in range(1,8):H.append(tuple(F(r.randrange(-3,4),6)*A*C**j*factorial(j) for k in range(4)))
    G=[sc(I,1/delta)]
    for m in range(1,8):
        v=Z
        for j in range(1,m+1):v=ma(v,mm(H[j],G[m-j]))
        G.append(sc(v,-1/delta));assert norm(G[m])<=D**m*factorial(m)/delta
        v=Z
        for j in range(m+1):v=ma(v,mm(G[j],H[m-j]))
        assert v==Z
    counts['matrix_inverse']+=1
# Literal cyclotomic pair arithmetic; relative cubic trace.
def a(x,y):return(x[0]+y[0],x[1]+y[1])
def m(x,y):u,v=x;s,t=y;return(u*s-v*t,u*t+v*s-v*t)
def rot(x,k):
    for _ in range(k%3):x=(-x[1],x[0]-x[1])
    return x
def pm(x,y):
    L=len(x);out=[(0,0)]*L
    for i,u in enumerate(x):
        for j,v in enumerate(y):q,k=divmod(i+j,L);out[k]=a(out[k],rot(m(u,v),q))
    return out
def plus(x,y):return list(map(a,x,y))
def sh(x):return [rot(x[-1],1)]+x[:-1]
def cube(x):return pm(pm(x,x),x)
for _ in range(300):
    L=3**r.randrange(1,4);c=[(r.randrange(-2,3),r.randrange(-2,3)) for i in range(L)];u,v,w=[c[i::3] for i in range(3)]
    rhs=plus(plus(cube(u),sh(cube(v))),sh(sh(cube(w))));rhs=plus(rhs,sh([(6*x,6*y) for x,y in pm(pm(u,v),w)]))
    assert cube(c)[::3]==rhs;counts['cubic_trace']+=1
print(dict(counts));print('fixtures',sum(v for k,v in counts.items() if k!='boolean_witnesses'))
