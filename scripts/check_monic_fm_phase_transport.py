"""Exact centered five-child phase transport, including endpoint wrap charges.
Original midpoint/phase tensor owners; no general residual deletion.
The standalone controls use an independent node replay. --actual uses FM.
"""
from math import comb
from random import Random
from itertools import product


def poly_add(a,b,m):return tuple((x+y)%m for x,y in zip(a,b))
def poly_scale(a,k,m):return tuple(k*x%m for x in a)
def poly_mul(a,b,m):
    return tuple(sum(comb(n,j)*a[j]*b[n-j] for j in range(n+1))%m for n in range(len(a)))
def exp_pd(q,J,m):return tuple(pow(q,j,m) for j in range(J))


def encode(v,m):
    J=len(v[0]);zero=(0,)*J
    return tuple(tuple(sum(q**k*x[j] for q,x in zip(range(-2,3),v))%m for j in range(J)) for k in range(3))+(v[0],v[4])


def decode(p,m):
    a,b,c,u,v=p;J=len(a);half=pow(2,-1,m)
    return (u,tuple((half*(z-y)-3*x-w)%m for y,z,x,w in zip(b,c,u,v)),
            tuple((x-z+3*y+3*w)%m for x,z,y,w in zip(a,c,u,v)),
            tuple((half*(z+y)-x-3*w)%m for y,z,x,w in zip(b,c,u,v)),v)


def shift_one(p,m):
    """Multiply by U=T^(g/5), U^5=exp(L), without expanding the packet."""
    a,b,c,u,v=p;E=exp_pd(1,len(a),m);Ev=poly_mul(E,v,m)
    return (poly_add(a,poly_add(Ev,poly_scale(v,-1,m),m),m),
            poly_add(poly_add(a,b,m),poly_add(poly_scale(Ev,-2,m),poly_scale(v,-3,m),m),m),
            poly_add(poly_add(poly_add(a,poly_scale(b,2,m),m),c,m),poly_add(poly_scale(Ev,4,m),poly_scale(v,-9,m),m),m),
            Ev,tuple((pow(2,-1,m)*(y+z)-x-3*w)%m for y,z,x,w in zip(b,c,u,v)))


def shift(p,k,m):
    """Arbitrary signed digit shift: quotient exponent and at most 4 wraps."""
    q,r=divmod(k,5)
    for _ in range(r):p=shift_one(p,m)
    E=exp_pd(q,len(p[0]),m)
    return tuple(poly_mul(x,E,m) for x in p)


def node_shift(v,k,m):
    """Independent direct five-node reference, not the moment formula."""
    out=[None]*5;J=len(v[0])
    for a,x in zip(range(-2,3),v):
        b=(a+k+2)%5-2;q=(a+k-b)//5
        out[b+2]=poly_mul(x,exp_pd(q,J,m),m)
    return tuple(out)


def phase_derivative_parents(b,r,g):
    """d[T^b gamma_j(L)] = T^b(b gamma_j+g gamma_(j-1)) dlog T."""
    return {j:c for j,c in ((r,b),(r+1,g)) if c}


def derivative(p,centre,g,m):
    """Coefficient of dlog T; project the phase-order tail separately.
    p contains PD polynomials with g/5 spaced exponents.
    """
    if g%5:raise ValueError('requires five children')
    a,b,c,u,v=p;step=g//5;J=len(a)
    M3=poly_add(b,poly_scale(poly_add(v,poly_scale(u,-1,m),m),6,m),m)
    def dpoly(x):return x[1:]+(0,)
    out=[]
    for x,y in ((a,b),(b,c),(c,M3)):
        out.append(poly_add(poly_add(poly_scale(x,centre,m),poly_scale(y,step,m),m),poly_scale(dpoly(x),g,m),m))
    for q,x in ((-2,u),(2,v)):
        out.append(poly_add(poly_scale(x,centre+q*step,m),poly_scale(dpoly(x),g,m),m))
    return tuple(out)


def endpoint_residual(m):
    """Actual n=1 centered endpoint difference on Y^(2g/5), side 1.
    Root factor Z^(2g/5) is external. Even phase residual is odd in bar.
    Odd phase residual times L is also odd in bar.
    """
    z=(0,0,0);one=(1,0,0);L=(0,1,0)
    even=(z,z,z,one,one)
    odd=(z,z,z,poly_scale(L,-1,m),L)
    out=[]
    for p in (even,odd):
        out.append(tuple(poly_add(a,poly_scale(b,-1,m),m) for a,b in zip(shift(p,1,m),shift(p,-1,m))))
    return tuple(out)


def check():
    rng=Random(369);counts=dict(shift=0,derivative=0,endpoint=0)
    for m,J in product((5,25,125),(3,6)):
        for _ in range(120):
            v=tuple(tuple(rng.randrange(m) for _ in range(J)) for _ in range(5));p=encode(v,m)
            assert decode(p,m)==v;counts['shift']+=1
            for k in (-126,-25,-6,-1,0,1,2,4,5,7,125):
                q=shift(p,k,m)
                assert q==encode(node_shift(v,k,m),m);counts['shift']+=1
                assert shift(q,-k,m)==p;counts['shift']+=1
            for g in (5,25,125):
                c=rng.randrange(-(g//5)//2+1,(g//5)//2+1)
                direct=tuple(tuple(((c+q*(g//5))*x[j]+g*(x[j+1] if j+1<J else 0))%m for j in range(J)) for q,x in zip(range(-2,3),v))
                assert derivative(p,c,g,m)==encode(direct,m);counts['derivative']+=1
                for b0 in range(-2,3):
                    for r in range(J):
                        assert sum(w*(v[0][j] if j<J else 0) for j,w in phase_derivative_parents(b0,r,g).items())%m==(b0*v[0][r]+g*(v[0][r+1] if r+1<J else 0))%m;counts['derivative']+=1
        # A phase polynomial truncation alone is not d-stable: the full
        # phase-order cutoff counts dlog T as one, so only grades <J-1
        # of its derivative are consumed. Tests above compare that formula
        # even on the displayed (arbitrary zero-extended) last coefficient.
    for m in (5,25,125):
        e,o=endpoint_residual(m)
        assert e[:3]==((0,2%m,0),((-10)%m,0,(-4)%m),(0,8%m,0));counts['endpoint']+=3
        assert o[:3]==((0,0,0),(0,0,(-8)%m),(0,(-10)%m,0));counts['endpoint']+=3
    print('PASS',sum(counts.values()),counts)


def check_actual():
    from check_monic_fm_fibres import Mixed,clean,diff
    from check_monic_fm_midpoint import Midpoint
    checks=0
    X=Mixed(125,25,5)
    for O,g in ((X.S,25),(X.T,5)):
        C=Midpoint(O,g);t=C.t;step=g//5;A=O.chart(g,1);B=O.chart(g,0);m=5**O.N
        root=tuple(2*step*x for x in O.Z(B)); assert all(x<b for x,b in zip(root,B.m))
        for j,v in ((0,(1,-4,6,-4,1)),(1,(-1,2,0,-2,1))):
            F={}
            for q,c in zip(range(-2,3),v):
                e=list(A.z);e[t]=q*step;e[-1]=2*step;a=list(A.z);a[t]=j
                if c:F[1,1,((),tuple(e),tuple(a))]=c
            F=clean(O,F);assert C.odd(F)==F
            H=C.encode(diff(O,g,C.decode(F)))
            # n=0, side=1: only the two endpoint faces can contribute.
            H={k:z for k,z in H.items() if k[0:2]==(0,1)}
            moments=[[0]*3 for _ in range(3)]
            for (n,s,(I,e,a)),c in H.items():
                if a[t]>=3:continue
                assert not I and e[:t]==root[:t] and not any(a[:t])
                assert e[t]%step==0
                q=e[t]//step
                for k in range(3):moments[k][a[t]]=(moments[k][a[t]]+c*q**k)%m
            assert tuple(map(tuple,moments))==endpoint_residual(m)[j][:3];checks+=1
    print('PASS',checks,'original odd endpoint residual controls')

if __name__=='__main__':
    import sys
    check()
    if '--actual' in sys.argv:check_actual()
