#!/usr/bin/env python3
"""Exact SU(2) tangent checks at Q8 points; no continuous Haar integration."""
from itertools import product
from random import Random


def mul(a,b):
    w,x,y,z=a; v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,
            w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)


def add(*xs): return tuple(map(sum,zip(*xs)))
def scale(a,n): return tuple(n*x for x in a)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def norm(a): return sum(x*x for x in a)


def jet(u,a,left):
    # Unit quaternion geodesic, derivative and second derivative at zero.
    return (u,mul(a,u) if left else mul(u,a),scale(u,-norm(a)))


def jmul(a,b):
    return (mul(a[0],b[0]),add(mul(a[1],b[0]),mul(a[0],b[1])),
            add(mul(a[2],b[0]),scale(mul(a[1],b[1]),2),mul(a[0],b[2])))


def run():
    rng=Random(1205); count=0
    units=[tuple(s*int(i==j) for i in range(4)) for j in range(4) for s in (-1,1)]
    for _ in range(512):
        us=[rng.choice(units) for i in range(4)]
        vs=[(0,)+tuple(rng.randrange(-3,4) for j in range(3)) for i in range(4)]
        js=[jet(u,v,bool(rng.randrange(2))) for u,v in zip(us,vs)]
        js=[j if i<2 else tuple(map(conj,j)) for i,j in enumerate(js)]
        p=jmul(jmul(jmul(js[0],js[1]),js[2]),js[3])
        assert abs(p[2][0])<=4*sum(map(norm,vs)); count+=1
        for j,v in zip(js,vs):
            assert abs(jmul(j,(rng.choice(units),(0,)*4,(0,)*4))[2][0])<=norm(v); count+=1
        # Native pair W=U0 U1; V(t)=exp(tA)V, U0(t)=W V(t)^-1.
        W,V=rng.choice(units),rng.choice(units); A=vs[0]
        j1=jet(V,A,True); j0=jmul((W,(0,)*4,(0,)*4),tuple(map(conj,j1)))
        assert jmul(j0,j1)==(W,(0,)*4,(0,)*4); count+=1
        assert norm(j0[1])+norm(j1[1])==2*norm(A); count+=1
    # 3D side-four source geometry, every spatial link four plaquette incidences.
    sites=list(product(range(4),repeat=3)); edges={(x,i):0 for x in sites for i in range(3)}
    def shift(x,i): return tuple((v+int(j==i))%4 for j,v in enumerate(x))
    for x in sites:
        for i in range(3):
            for j in range(i+1,3):
                for e in ((x,i),(shift(x,i),j),(shift(x,j),i),(x,j)): edges[e]+=1
    assert set(edges.values())=={4}; count+=len(edges)
    print('PASS',count,'exact tangent/incidence checks; not Haar or physical gap')


if __name__=='__main__': run()
