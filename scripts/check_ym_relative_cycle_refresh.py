"""Exact finite controls for relative forest and auxiliary cube projection; no Wilson continuum execution."""
from itertools import permutations, product
from fractions import Fraction as F
from collections import Counter

checks=0
def check(b):
    global checks
    assert b
    checks+=1

G=list(permutations(range(3))); one=(0,1,2)
def mul(a,b): return tuple(a[b[i]] for i in range(3))
def inv(a): return tuple(a.index(i) for i in range(3))
def w(*a):
    r=one
    for x in a:r=mul(r,x)
    return r
def trace(a):return sum(i==x for i,x in enumerate(a))

# Boundary roots 0,3; forest edges 0->1 and 3->2.  Chords 1->2,0->2.
# Relative transport is not conjugated away at either fixed boundary root.
E=((0,1),(3,2),(1,2),(0,2))
def act(q,h):return tuple(w(h[a],x,inv(h[b])) for (a,b),x in zip(E,q))
def chart(q):
    h=(one,q[0],q[1],one)
    z=act(q,h)
    return h,z[2:]
def reopen(h,c):return act((one,one,*c),tuple(map(inv,h)))
def wt(q,ex):
    # Closed paths using an exterior 3->0 transport and two relative chords.
    h,c=chart(q)
    return (1+trace(w(c[0],ex)))*(2+trace(w(c[1],inv(c[0]))))
counts=Counter()
for q in product(G,repeat=4):
    h,c=chart(q); check(reopen(h,c)==q);counts[c]+=1
    for s,t in product(G,repeat=2):
        qq=act(q,(one,s,t,one)); check(chart(qq)[1]==c)
    for ex in G:check(wt(q,ex)==wt((one,one,*c),ex))
check(len(counts)==36);check(all(v==36 for v in counts.values()))
for ex in G:
    z=sum(wt(q,ex) for q in product(G,repeat=4))
    zr=sum(wt((one,one,*c),ex) for c in product(G,repeat=2))
    check(z==36*zr)
    for x in G:
        a=sum(wt(q,ex) for q in product(G,repeat=4) if chart(q)[1][0]==x)
        b=sum(wt((one,one,*c),ex) for c in product(G,repeat=2) if c[0]==x)
        check(a*zr==b*z)
# Separate conjugacy labels do not determine the joint cycle observable.
a=(1,0,2);b=(0,2,1);check(trace(a)==trace(b));check(trace(mul(a,a))!=trace(mul(a,b)))

# Literal periodic cube base containment for the full vertex star.
for L in range(3,9):
    for n in range(2,L+1):
        for x in range(L):
            origins=[o for o in range(L) if {x,(x-1)%L}<={(o+j)%L for j in range(n)}]
            check(len(origins)>=n-1)
        check(F((n-1)**4,n**4)>=F(1,16))
# On a 1D periodic finite gauge residual, check each nonempty character sector.
for L in range(3,8):
    for n in range(2,L+1):
        stars=[{x for x in range(L) if {x,(x-1)%L}<={(o+j)%L for j in range(n)}} for o in range(L)]
        for s in range(1,1<<L):
            active={x for x in range(L) if s>>x&1}
            check(sum(bool(active&t) for t in stars)>=n-1)

# Exact two-block negative anticommutator budget on a positive two-sign law.
# E_x,E_y on centered span of x,y; inner product G=[[1,r],[r,1]].
for A in range(1,20):
    for B in range(1,20):
        r=F(A-B,A+B);rho=abs(r)
        for a,b in product(range(-3,4),repeat=2):
            # Q_x f = a(x-r*y); Q_y f = b(y-r*x)
            normsum=(1-r*r)*(a*a+b*b)
            cross=-2*a*b*r*(1-r*r)
            check(cross+rho*normsum>=0)
            check((1-rho)*normsum<=normsum+cross)
        # Exact extremizer for the conditional correlation.
        check((1-r*r)>0)
print(f'{checks} exact assertions PASS')
