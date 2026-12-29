from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
import sympy as s

checks = 0
def ck(v):
    global checks
    assert v
    checks += 1

# Six spatial colours, periodic faces, unique private opposing link for
# each of the four staples incident to a given spatial link.
for L in (4,6,8):
    def shift(x,j):
        return tuple((z+(i==j))%L for i,z in enumerate(x))
    def col(e):
        x,i=e
        return i,sum(x[j] for j in range(3) if j!=i)%2
    inc=defaultdict(list)
    for x in product(range(L),repeat=3):
        for i,j in combinations(range(3),2):
            face=((x,i),(shift(x,i),j),(shift(x,j),i),(x,j))
            ck(len(set(map(col,face)))==4)
            for k,e in enumerate(face):
                inc[e].append((frozenset(face),face[(k+2)%4]))
    for e,items in inc.items():
        ck(len(items)==4)
        opposite_colour=(e[1],1-col(e)[1])
        ck(all(col(o)==opposite_colour for _,o in items))
        for p,o in items:
            ck(o!=e and o[1]==e[1] and o in p)
            ck(all(o not in q for q,_ in items if q!=p))
            ck(all(col(l)!=opposite_colour for l in p if l!=o))

# Exact signed conditional affine variance. Nonuniform compact finite
# quaternion-coordinate comparator: conditional independence only within
# a selected colour, and no independent-staple assumption.
qs=[(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),
    (0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def mul(a,c): return tuple(c*x for x in a)
for mass in ((1,2,3,4,5,6,7,8),(8,1,3,2,7,5,6,4),(1,)*8):
    p=[F(m,sum(mass)) for m in mass]
    E=lambda xs:sum(w*x for w,x in zip(p,xs))
    var=lambda xs:E([x*x for x in xs])-E(xs)**2
    mu=tuple(E([q[k] for q in qs]) for k in range(4))
    tr=1-dot(mu,mu)
    ck(tr>0)
    for j in range(8):
        for k in range(8):
            for a,b in ((2,-3),(-1,1),(0,2)):
                v=add(mul(qs[j],a),mul(qs[k],b))
                X=[dot(v,q) for q in qs]
                A=[dot(qs[j],q) for q in qs]
                B=[dot(qs[k],q) for q in qs]
                ck(var(X)==a*a*var(A)+b*b*var(B)+2*a*b*(E([x*y for x,y in zip(A,B)])-E(A)*E(B)))
                c=add(mul(qs[j],a),mul(qs[k],b))
                # Private opposite-link variation rotates/refects a unit
                # vector; model with a signed coordinate permutation.
                V=[add(c,mul((q[2],-q[0],q[3],q[1]),b)) for q in qs]
                m=tuple(E([v[i] for v in V]) for i in range(4))
                ck(E([dot(v,v) for v in V])==dot(m,m)+b*b*tr)
                ck(E([dot(v,v) for v in V])>=b*b*tr)
    # Two independent link variables *inside a colour*, with signed marks.
    for a,b in product((-2,-1,0,1,2),repeat=2):
        f=[a*q[0]+b*r[1] for q in qs for r in qs]
        w=[x*y for x in p for y in reversed(p)]
        m=sum(x*y for x,y in zip(w,f))
        v=sum(x*y*y for x,y in zip(w,f))-m*m
        ck(v==a*a*var([q[0] for q in qs])+b*b*(sum(x*q[1]**2 for x,q in zip(reversed(p),qs))-sum(x*q[1] for x,q in zip(reversed(p),qs))**2))

# Diffusion obstruction: two alternating pair projections (three copies
# each in a six-readout mean) generate a positive lazy cycle. No claim
# this is a Wilson configuration or a Wilson counterexample.
for N in (4,8,12,16,20,24,32,40,64,128):
    def Pval(f,i):return (2*f[i]+f[(i-1)%N]+f[(i+1)%N])/4
    f=[F(min(i,N-i))-F(N,4) for i in range(N)]
    ck(sum(f)==0)
    V=sum(x*x for x in f)/N
    D=sum(x*(x-Pval(f,i)) for i,x in enumerate(f))/N
    ck(V==F(N*N+8,48))
    ck(D==F(1,4))
    ck(D/V==F(12,N*N+8))
    g=f[:]
    for _ in range(N):g=[Pval(g,i) for i in range(N)]
    energy=sum(x*(x-y) for x,y in zip(f,g))/N
    ck(0<=energy<=N*D)
    # A contiguous half-cycle reaches the exact conductance 1/N.
    cut=set(range(N//2))
    flow=sum(F(1,4*N) for i in cut for j in ((i-1)%N,(i+1)%N) if j not in cut)
    ck(flow/F(len(cut),N)==F(1,N))
    if N<=12:
        for size in range(1,N//2+1):
            for Fset in combinations(range(N),size):
                A=set(Fset)
                W=sum(F(1,4*N) for i in A for j in ((i-1)%N,(i+1)%N) if j not in A)
                ck(W/F(size,N)>=F(1,N))
    if N<=16:
        def match(phase):
            return s.Matrix(N,N,lambda i,j:s.Rational(1,2) if j==i or j==(i+(1 if (i-phase)%2==0 else -1))%N else 0)
        E0,E1=match(0),match(1)
        ck(E0*E0==E0 and E1*E1==E1)
        ck((E0+E1)/2==s.Matrix(N,N,lambda i,j:s.Rational(1,2) if i==j else s.Rational(1,4) if j in ((i-1)%N,(i+1)%N) else 0))

# Rational polynomial certificates (no order theorem inferred from ring).
a,b,x,y=s.symbols('a b x y')
ck(s.expand((a*x+b*y)**2-a*a*x*x-b*b*y*y-2*a*b*x*y)==0)
ck(s.expand((x+y)**2+(x-y)**2-2*x*x-2*y*y)==0)
print(f'PASS {checks} exact assertions')
