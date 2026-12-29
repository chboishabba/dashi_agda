"""PM19-21 finite exact checks; not continuous Wilson gap verification."""
from fractions import Fraction as F
from itertools import product
from math import comb
import sympy as S

checks = 0
def ck(x):
    global checks
    assert x
    checks += 1

def conv(a,b):
    n=len(a)
    return [sum(a[j]*b[(i-j)%n] for j in range(n)) for i in range(n)]

def power(a,k):
    out=[F(1)]+[F(0)]*(len(a)-1)
    for _ in range(k):
        out=conv(out,a)
    return out

# Exact mixture identity on finite cyclic controls; heat estimates are analytical.
for n in range(2,7):
    p=[F(1,n)]*n
    q=[F(i+1,n*(n+1)//2) for i in range(n)]
    for theta in [F(1,8),F(1,3),F(3,4)]:
        k=[theta*x+(1-theta)*y for x,y in zip(p,q)]
        for m in range(1,9):
            terms=[(comb(m,j)*theta**j*(1-theta)**(m-j),
                    conv(power(p,j),power(q,m-j))) for j in range(m+1)]
            out=[sum(w*v[i] for w,v in terms) for i in range(n)]
            ck(out==power(k,m))
            ck(sum(w for w,v in terms)==1)
            bad=terms[0][0]
            ck(all(abs(x-F(1,n))<=bad*max(abs(y-F(1,n)) for y in power(q,m)) for x in out))

# Literal spatial staple opposite-edge inventory of a nonaliased 4D torus.
N=3
def step(x,i,d=1):
    y=list(x); y[i]=(y[i]+d)%N; return tuple(y)
for x in product(range(N),repeat=4):
    for i in range(1,4):
        other=[j for j in range(1,4) if j!=i]
        opposites=[(step(x,j,d),i) for j in other for d in [-1,1]]
        ck(len(set(opposites))==4)
        ck((x,i) not in opposites)
        ck(all(y[0]==x[0] for y,i0 in opposites))
        ck(len({(step(y,0),i0) for y,i0 in opposites}.intersection(opposites))==0)

# Actual SU2 unit quaternion staple vectors, sum-zero cancellation.
I=S.Matrix([1,0,0,0]); J=S.Matrix([0,1,0,0]);
tri=[I,S.Matrix([-S.Rational(1,2),S.sqrt(3)/2,0,0]),
       S.Matrix([-S.Rational(1,2),-S.sqrt(3)/2,0,0])]
zero=S.zeros(4,1)
ck(sum(tri,zero)==zero)
ck(all(v.dot(v)==1 for v in tri+[I,-I,J,-J]))
ck(sum([I,-I,J,-J],zero)==zero)
for pos in range(4):
    for sign in [-1,1]:
        v=tri.copy(); v.insert(pos,sign*I)
        ck(sum(v,zero)==sign*I)
        for q in tri+[I,-I,J,-J]:
            ck(sum(1-q.dot(z) for z in v)==4-sign*q.dot(I))

# Periodic conditional column without fields has uniform marginal, even with
# a nontrivial positive convolution; one-site tilt exactly as in PM21.
for n in range(2,6):
    k=[F(i+1,n*(n+1)//2) for i in range(n)]
    for T in range(2,5):
        mass=[F(0)]*n
        for x in product(range(n),repeat=T):
            w=F(1)
            for t in range(T): w*=k[(x[(t+1)%T]-x[t])%n]
            mass[x[0]]+=w
        ck(len(set(mass))==1)
        tilt=[F(i+1) for i in range(n)]
        tilted=[x*y for x,y in zip(mass,tilt)]
        ck([x/sum(tilted) for x in tilted]==[x/sum(tilt) for x in tilt])

# Transport integral primitive and deterministic comparison constants.
s,b,L=S.symbols('s b L', positive=True)
primitive=S.log(s/(8*s+4*b+L))/(4*(4*b+L))
ck(S.simplify(S.diff(primitive,s)-1/(4*s*(8*s+4*b+L)))==0)
for m in range(1,101):
    ss=F(1,256*m)
    ck(12*ss*(1+8*m)<=F(108,256)<F(1,2))
    ck(F(1,4)+F(1,8)+F(1,8)==F(1,2))
print(f'{checks} exact assertions PASS')
