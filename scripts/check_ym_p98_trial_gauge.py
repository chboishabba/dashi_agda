"""Exact finite tests for P98 trial gauge and positive defect augmentation."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import sympy as S

checks = 0

def ck(x):
    global checks
    assert x
    checks += 1

I = (Q(1), Q(0), Q(0), Q(0))
Z = (Q(0),)*4

def mul(a,b):
    w,x,y,z=a; v,p,q,r=b
    return (w*v-x*p-y*q-z*r,w*p+x*v+y*r-z*q,w*q-x*r+y*v+z*p,w*r+x*q-y*p+z*v)

def inv(a): return (a[0],-a[1],-a[2],-a[3])
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sc(t,a): return tuple(t*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pmul(a,b):
    return [tuple(sum(mul(a[j],b[k-j])[i] for j in range(k+1)) for i in range(4)) for k in range(4)]
def pinv(a): return [inv(x) for x in a]

def cayley_jet(y,v=Z):
    # Cayley(t*y+t^2*v) through cubic order, y and v imaginary.
    return [I,y,add(v,sc(-dot(y,y)/2,I)),add(sc(-dot(y,v),I),sc(-dot(y,y)/4,y))]

def energy(edges, edgejets, gauges):
    out=[Q(0)]*4
    for (i,j),e in zip(edges,edgejets):
        p=pmul(pmul(gauges[i],e),pinv(gauges[j]))
        for k in range(1,4): out[k]-=p[k][0]
    return out

rng=Random(98412)
for n,edges in [(2,[(0,1)]*6),(8,[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2])]:
    B=S.zeros(len(edges),n-1)
    for k,(i,j) in enumerate(edges):
        if i: B[k,i-1]=1
        if j: B[k,j-1]=-1
    L=B.T*B; H=-L.inv()*B.T
    P=S.eye(len(edges))+B*H
    ck(P.T==P and P*P==P and B.T*P==S.zeros(n-1,len(edges)))
    for _ in range(64):
        z=S.Matrix([[rng.randrange(-4,5) for j in range(3)] for e in edges]); y=H*z; p=z+B*y
        ck(B.T*p==S.zeros(n-1,3))
        im=lambda row: (Q(0),*(Q(x) for x in row))
        es=[cayley_jet(im(z.row(i))) for i in range(len(edges))]
        ys=[Z]+[im(y.row(i)) for i in range(n-1)]
        trial=[cayley_jet(v) for v in ys]
        val=energy(edges,es,trial)
        ck(val[1]==0 and val[2]==sum(Q(x)**2 for x in p)/2)
        for _ in range(4):
            vs=[Z]+[(Q(0),*(Q(rng.randrange(-5,6)) for j in range(3))) for i in range(n-1)]
            other=[cayley_jet(a,b) for a,b in zip(ys,vs)]
            ck(energy(edges,es,other)==val)
        # A nonstationary first-order gauge pays an exact quadratic loss.
        dy=S.Matrix([[rng.randrange(-3,4) for j in range(3)] for i in range(n-1)])
        other=[cayley_jet(Z)]+[cayley_jet(im((y+dy).row(i))) for i in range(n-1)]
        ck(energy(edges,es,other)[2]-val[2]==sum(Q(x)**2 for x in B*dy)/2)

# Exact positive flag disintegration on a correlated retained law.
for _ in range(80):
    base=[Q(rng.randrange(1,25)) for i in range(5)]
    weights=[[Q(rng.randrange(1,17),16) for j in range(4)] for i in base]
    norm=sum(base); mu=[x/norm for x in base]
    joint={(i,d):mu[i]*__import__('math').prod((1-w if b else w) for w,b in zip(weights[i],d)) for i in range(5) for d in product((0,1),repeat=4)}
    ck(sum(joint.values())==1)
    for i in range(5): ck(sum(v for (j,d),v in joint.items() if j==i)==mu[i])
    for bits in product((0,1),repeat=4):
        selected=[j for j,b in enumerate(bits) if b]
        lhs=sum(v for (i,d),v in joint.items() if all(d[j] for j in selected))
        rhs=sum(mu[i]*__import__('math').prod(1-weights[i][j] for j in selected) for i in range(5))
        ck(lhs==rhs)
    zero=(0,)*4; mass=sum(joint[i,zero] for i in range(5))
    trial=[mu[i]*__import__('math').prod(weights[i]) for i in range(5)]
    ck(all(joint[i,zero]/mass==trial[i]/sum(trial) for i in range(5)))
print(f'{checks} exact assertions PASS')
