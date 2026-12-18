#!/usr/bin/env python3
"""P.34 exact local colour, SU2 soft feedback and conditional cumulant controls."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
from math import prod

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

# Actual even-periodic original plaquettes, including the seams and raw separator.
for L in (4,6,8):
    sites=list(product(range(L),repeat=4))
    def step(x,i): return tuple((a+(j==i))%L for j,a in enumerate(x))
    def colour(e):
        x,i=e
        return (i,sum(x[j] for j in range(4) if j!=i)%2)
    def retained(e): return any(a in (0,L//2) for a in e[0])
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            check(len(set(p))==4)
            check(len({colour(e) for e in p})==4)
            for c in {(d,b) for d in range(4) for b in range(2)}:
                check(sum(colour(e)==c and not retained(e) for e in p)<=1)
    # Three spatial directions restricted to the middle slice use six colours.
    check(len({colour((x,i)) for x in sites if x[3]==0 for i in range(3)})==6)

# Six unit quaternion staples summing to r I; choose a positive staple derivative.
I=(F(1),F(0),F(0),F(0)); J=(F(0),F(0),F(1),F(0)); zero=(F(0),)*4
X=(F(0),F(1),F(0),F(0));
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(t,x): return tuple(t*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
units=[tuple(F(int(i==j)) for i in range(4)) for j in range(4)]
for n in range(2,42):
    t=F(1,n); r=4*t/(1+t*t); c=(1-t*t)/(1+t*t)
    staples=[I,I,sc(-1,I),sc(-1,I),add(sc(r/2,I),sc(c,J)),add(sc(r/2,I),sc(-c,J))]
    check(all(dot(s,s)==1 for s in staples)); check(tuple(map(sum,zip(*staples)))==sc(r,I))
    for u in units+[sc(-1,u) for u in units]:
        # Real quaternion trace convention Re(u S), derivative of +I staple is X.
        f=mul(mul(X,u),sc(r,I))[0]; h=mul(u,X)[0]
        check(f==r*h)
        check(6-sum(mul(u,s)[0] for s in staples)>=6-r)
    # Discrete symmetric Haar tensor control only; not continuous tilted integration.
    for beta in (F(1),F(4),F(16)):
        w=[F(3),F(2),F(2),F(2),F(1),F(2),F(2),F(2)]; U=units+[sc(-1,u) for u in units]
        m=sum(z*u[1]**2 for z,u in zip(w,U))/sum(w)
        a=beta*r*r*m; b=beta*r*m; d=beta*m
        check(b*b==a*d); check(b*b/a==d)
        for ridge in (F(1,10),F(1,100),F(1,1000)):
            check(b*b/a-b*b/(a+ridge)==d*ridge/(a+ridge))
            check(0<=b*b/a-b*b/(a+ridge)<=d)

# Exact conditional-product cumulants and local variance budgets on finite carriers.
rng=Random(369)
for _ in range(120):
    w=[[F(rng.randint(1,5)) for _ in range(2)] for _ in range(3)]
    w=[[x/sum(v) for x in v] for v in w]
    xs=list(product(range(2),repeat=3)); p=[prod(w[i][x[i]] for i in range(3)) for x in xs]
    f=[[F(rng.randint(-5,5),3) for _ in range(2)] for _ in range(3)]
    def E(y): return sum(a*b for a,b in zip(p,y))
    z=[[f[i][x[i]] for x in xs] for i in range(3)]
    v=[E([a*a for a in y])-E(y)**2 for y in z]
    s=[sum(a) for a in zip(*z)]
    check(E([a*a for a in s])-E(s)**2==sum(v))
    for i,j in combinations(range(3),2):
        check(E([a*b for a,b in zip(z[i],z[j])])==E(z[i])*E(z[j]))
        check(E([a*a*b for a,b in zip(z[i],z[j])])==E([a*a for a in z[i]])*E(z[j]))
    check(E([a*b*c for a,b,c in zip(*z)])==prod(E(y) for y in z))
# Independent adjoint rotation averaging: off-tail blocks vanish, same-tail survives.
rots=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
for _ in range(50):
    B=[[F(rng.randrange(-9,10),3) for j in range(3)] for i in range(3)]
    check(all(sum(r[i]*B[i][j]*s[j] for r,s in product(rots,repeat=2))==0 for i,j in product(range(3),repeat=2)))
    check(all(sum(r[i]*B[i][i]*r[i] for r in rots)==4*B[i][i] for i in range(3)))

# Correlated finite carrier: genuine colour score projections, ridge iteration,
# conditional zero means, energy telescope and selected-cycle defect bound.
xs=list(product((-1,1),repeat=3)); n=len(xs)
w=[F(2)**(x[0]*x[1]+x[1]*x[2]) for x in xs]; w=[a/sum(w) for a in w]
def ip(f,h): return sum(a*b*c for a,b,c in zip(w,f,h))
def sub(f,h): return [a-b for a,b in zip(f,h)]
def project(f,i,ridge):
    out=[F(0)]*n
    for rest in product((-1,1),repeat=2):
        ids=[j for j,x in enumerate(xs) if tuple(x[k] for k in range(3) if k!=i)==rest]
        z=sum(w[j] for j in ids); mean=sum(w[j]*xs[j][i] for j in ids)/z
        scores={j:F(xs[j][i])-mean for j in ids}
        a=sum(w[j]*scores[j]**2 for j in ids)/z
        b=sum(w[j]*scores[j]*f[j] for j in ids)/z
        for j in ids: out[j]=scores[j]*b/(a+ridge)
        check(sum(w[j]*out[j] for j in ids)==0)
    return out
for _ in range(16):
    f=[F(rng.randint(-5,5),3) for x in xs]; y=f[:]; energy=[]; starts=[]
    ridge=F(1,8)
    for _ in range(4):
        starts.append(y[:]); E=F(0)
        for i in range(3):
            z=project(y,i,ridge); p=project(y,i,F(0)); next_y=sub(y,z)
            check(ip(y,y)-ip(next_y,next_y)>=ip(z,z))
            check(project(p,i,F(0))==p)
            check(ip(sub(p,z),sub(p,z))<=ip(p,p))
            E+=ip(z,z); y=next_y
        energy.append(E)
    check(sum(energy)<=ip(f,f))
    j=min(range(4),key=lambda j:energy[j]); check(4*energy[j]<=ip(f,f))
    # The chosen cycle start is approximately orthogonal in the ridge norm.
    check(sum(ip(project(starts[j],i,ridge),project(starts[j],i,ridge)) for i in range(3))<=18*energy[j])
print(f'{checks} exact assertions PASS')
