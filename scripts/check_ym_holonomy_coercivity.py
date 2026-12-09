"""Exact finite controls for original Wilson holonomy coercivity.
No continuous Haar integration or physical transfer computation.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb
from random import Random

checks = 0

def ck(b):
    global checks
    assert b
    checks += 1


def move(x, d, step=1):
    y = list(x)
    y[d] += step
    return tuple(y)


def path(a, b):
    x = a
    out = []
    for d in range(3):
        while x[d] != b[d]:
            y = move(x, d, 1 if x[d] < b[d] else -1)
            out.append((x, y))
            x = y
    return out


def edge(x, y):
    d = next(i for i in range(3) if x[i] != y[i])
    assert sum(abs(i-j) for i, j in zip(x, y)) == 1
    return (min(x, y), d)


def reroute(a, b, private, shape):
    out = []
    for x, y in path(a, b):
        if edge(x, y) not in private:
            out.append((x, y))
            continue
        # Private edges point in axis 1; detour in axis 2.
        step = 1 if x[2] + 1 < shape[2] else -1
        x1, y1 = move(x, 2, step), move(y, 2, step)
        out.extend(((x, x1), (x1, y1), (y1, y)))
    return out


def anchors(shape):
    return list(product(*(range(1, n-1, 4) for n in shape)))


def plaquette(x):
    x1, x2 = move(x, 0), move(x, 1)
    x12 = move(x1, 1)
    return [(x,x1), (x1,x12), (x12,x2), (x2,x)]


def incident4(x, d, shape):
    return {((x if s == 0 else tuple((v-(i==j))%n for i,(v,n) in enumerate(zip(x,shape)))), min(d,j), max(d,j)) for j in range(4) if j!=d for s in (0,1)}


# Actual coordinate boxes, including rectangular and whole-period blocks.
for shape in ((6,6,6), (8,9,7), (10,10,10), (12,9,8), (13,14,9)):
    sites = list(product(*(range(n) for n in shape)))
    aa = anchors(shape)
    private = {(move(x,0),1) for x in aa}
    ck(len(private)==len(aa))
    face_sets = [incident4((*x,0),d,(*shape,5)) for x,d in private]
    for fs in face_sets:
        ck(len(fs)==6)
    ck(sum(map(len,face_sets))==len(set().union(*face_sets)))
    for x in aa:
        pp = [edge(a,b) for a,b in plaquette(x)]
        ck(len(set(pp)&private)==1)
        ck(all(all(0<=q<n for q,n in zip(y,shape)) for ab in plaquette(x) for y in ab))
    counts = Counter()
    for r in sites:
        for x in aa:
            pp = reroute(r,x,private,shape)
            ck((not pp and r==x) or (pp[0][0]==r and pp[-1][1]==x))
            ck(all(a[1]==b[0] for a,b in zip(pp,pp[1:])))
            ck(all(edge(a,b) not in private for a,b in pp))
            ck(all(all(0<=q<n for q,n in zip(y,shape)) for ab in pp for y in ab))
            ck(len(pp)<=9*max(shape))
            counts.update(edge(a,b) for a,b in pp)
    ck(max(counts.values())<=12*max(shape)**4)

# Exact adjoint matrices for quaternion units; diagonal SO(3) rotations.
rots = ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1))

def rot(r,v): return tuple(a*b for a,b in zip(r,v))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def norm2(a): return sum(x*x for x in a)
def mul(a,b): return tuple(x*y for x,y in zip(a,b))

rng=Random(984408)
shape=(7,7,7)
sites=list(product(*(range(n) for n in shape)))
aa=anchors(shape)
private={(move(x,0),1) for x in aa}
links={(x,d):rots[0] for x in sites for d in range(3) if x[d]+1<shape[d]}
for i,x in enumerate(aa): links[(move(x,0),1)]=rots[1+i%3]
# Independent arbitrary site gauges (finite exact subgroup).
gauges={x:rng.choice(rots) for x in sites}
links={ (x,d):mul(mul(gauges[x],u),gauges[move(x,d)]) for (x,d),u in links.items() }

def transport(pp):
    u=rots[0]
    for x,y in pp: u=mul(u,links[edge(x,y)])
    return u

for _ in range(35):
    z={x:tuple(rng.randrange(-3,4) for _ in range(3)) for x in sites}
    energy={ (x,d):norm2(sub(z[x],rot(u,z[move(x,d)]))) for (x,d),u in links.items() }
    total=sum(energy.values())
    mass=sum(norm2(v) for v in z.values())
    # Exact telescoping and holonomy inequality on every root-to-anchor path.
    lhs=0; rhs=0
    for r in sites:
        fixed=0
        for x in aa:
            pp=reroute(r,x,private,shape)
            t=transport(pp)
            p=transport(plaquette(x))
            w=rot(t,z[r])
            fixed+=norm2(sub(rot(p,w),w))
            actual=norm2(sub(rot(p,z[x]),z[x]))
            ck(actual<=4*sum(energy[edge(a,b)] for a,b in plaquette(x)))
            diff=norm2(sub(z[x],w))
            ck(diff<=len(pp)*sum(energy[edge(a,b)] for a,b in pp))
            ck(norm2(sub(rot(p,w),w))<=2*actual+8*diff)
            rhs+=2*actual+8*len(pp)*sum(energy[edge(a,b)] for a,b in pp)
        ck(fixed>=4*norm2(z[r]))
        lhs+=fixed
    ck(4*mass<=lhs<=rhs)
    ck(mass<=100*max(shape)**2*total)

# Quaternion commutator: exact rational Cayley points and rotation action.
def qm(a,b):
    s,*v=a; t,*w=b
    cross=(v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0])
    return (s*t-sum(x*y for x,y in zip(v,w)),*(s*y+t*x+c for x,y,c in zip(v,w,cross)))
def qi(a): return (a[0],*(-x for x in a[1:]))
def cayley(v):
    s=norm2(v)
    return ((1-s)/(1+s),*(2*x/(1+s) for x in v))
def cross(v,w): return (v[1]*w[2]-v[2]*w[1],v[2]*w[0]-v[0]*w[2],v[0]*w[1]-v[1]*w[0])
for _ in range(250):
    u,v=[cayley(tuple(Q(rng.randint(-5,5),7) for _ in range(3))) for j in range(2)]
    ck(norm2(u)==norm2(v)==1)
    c=qm(qm(qm(u,v),qi(u)),qi(v))
    ck(1-c[0]==2*norm2(cross(u[1:],v[1:])))
    x=tuple(Q(rng.randint(-5,5),3) for _ in range(3))
    y=qm(qm(u,(0,*x)),qi(u))[1:]
    ck(norm2(sub(y,x))==4*norm2(cross(u[1:],x)))
    # The singlet tensor is exactly fixed: rotation preserves inner product.
    basis=[tuple(Q(i==j) for i in range(3)) for j in range(3)]
    rb=[qm(qm(u,(0,*e)),qi(u))[1:] for e in basis]
    ck(all(sum(r[i]*r[j] for r in rb)==int(i==j) for i in range(3) for j in range(3)))

# Finite independent Bernoulli lower-tail bound via exact 1/2 Chernoff.
for n in range(1,21):
    for p in (Q(1,8),Q(1,4),Q(1,2),Q(3,4)):
        k=int(n*p/2)
        prob=sum(Q(comb(n,j))*p**j*(1-p)**(n-j) for j in range(k+1))
        ck(prob<=2**k*(1-p/2)**n)

print(f'{checks} exact assertions PASS')
