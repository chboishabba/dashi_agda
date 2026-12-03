#!/usr/bin/env python3
"""Exact rational native 16-contour inverse-coordinate and Wilson quartic comparison.
Finite side-four, coarse side-two, actual root-tree chart; not a continuum beta sign.
"""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from time import monotonic

D=4
N=3
Z=(Q(0),)*4
ONE=(Q(1),Q(0),Q(0),Q(0))
I=(ONE,)+(Z,)*N

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sc(x,a): return tuple(a*b for b in x)
def qm(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def pa(a,b): return tuple(add(x,y) for x,y in zip(a,b))
def ps(a,c): return tuple(sc(x,c) for x in a)
def pm(a,b):
    out=[Z]*(N+1)
    for i,x in enumerate(a):
        if not any(x): continue
        for j,y in enumerate(b[:N+1-i]):
            if any(y): out[i+j]=add(out[i+j],qm(x,y))
    return tuple(out)
def chain(*xs):
    out=I
    for x in xs: out=pm(out,x)
    return out
def conj(x): return tuple((a,-b,-c,-d) for a,b,c,d in x)
def exp(x):
    assert x[0]==Z
    out=I; p=I
    for n in range(1,N+1):
        p=pm(p,x); out=pa(out,ps(p,Q(1,factorial(n))))
    return out
def log(x):
    assert x[0]==ONE
    y=pa(x,ps(I,-1));p=I;out=(Z,)*(N+1)
    for n in range(1,N+1):
        p=pm(p,y);out=pa(out,ps(p,Q((-1)**(n+1),n)))
    assert all(a[0]==0 for a in out)
    return out
def avg(xs):
    out=(Z,)*(N+1)
    for x in xs:out=pa(out,x)
    return ps(out,Q(1,len(xs)))
def comm(a,b): return add(qm(a,b),sc(qm(b,a),-1))
def vdot(a,b): return sum(x*y for x,y in zip(a[1:],b[1:]))
def step(x,a,L):return tuple((v+(j==a))%L for j,v in enumerate(x))
def root(x):return tuple(v//2 for v in x)
def parity(x):return tuple(v%2 for v in x)
def selected(p,a): return p[a]==1 and all(p[j]==0 for j in range(D) if j!=a)
def tree(p,a):return p[a]==0 and all(p[j]==0 for j in range(a+1,D))
def point(b,p):return tuple(2*x+y for x,y in zip(b,p))
def rel(b,p,a):
    if selected(p,a) or tree(p,a): return Z
    # Sparse one-root support with deterministic noncommuting directions.
    if b!=(0,0,0,0):return Z
    return (Q(0),)+tuple(Q((3*a+sum((j+1)*v for j,v in enumerate(p))+k*k)%7-3,8) for k in (1,2,3))
def series(x): return exp((Z,x,Z,Z))
def paths(b,a,V):
    rows=[]
    for p in product((0,1),repeat=D):
        x=point(b,p); y=step(x,a,4)
        if p[a]==0: rows.append((pm(V[x,a],V[y,a]),I))
        else: rows.append((V[x,a],V[y,a]))
    return rows
def res(rows,w,implicit):
    W=exp(w)
    if implicit:return avg([log(chain(l,W,r)) for l,r in rows])
    h=avg([log(chain(l,W,r,conj(W))) for l,r in rows])
    return log(pm(exp(h),W))
def solve(rows,implicit):
    w=[Z]*(N+1)
    for n in range(1,N+1):
        w[n]=sc(res(rows,tuple(w),implicit)[n],-1)
    assert not any(any(x) for x in res(rows,tuple(w),implicit))
    return tuple(w)

def fine_curl(links):
    out={}
    for x in product(range(4),repeat=D):
        for a in range(D):
            for b in range(a+1,D):
                out[x,a,b]=add(add(links[x,a],links[step(x,a,4),b]),
                    sc(add(links[step(x,b,4),a],links[x,b]),-1))
    return out

def section(coarse):
    return {(x,a):coarse[root(x),a] if parity(x)[a]==1 else Z
            for x in product(range(4),repeat=D) for a in range(D)}

def first_contours(v,b,a):
    out=[]
    for p in product((0,1),repeat=D):
        x=point(b,p); y=step(x,a,4)
        out.append(add(v[x,a],v[y,a]))
    return out

def vmean(vs):return sc(tuple(sum(v[k] for v in vs) for k in range(4)),Q(1,len(vs)))

def pivot_jets(v,z):
    """Degree 0,1,2 in s of cubic inverse-pivot difference at v+s z."""
    mean_v={}; mean_z={}; d0={};d1={};d2={}
    for b in product(range(2),repeat=D):
        for a in range(D):
            key=b,a; h=first_contours(v,b,a);k=first_contours(z,b,a)
            H=vmean(h);K=vmean(k);mean_v[key]=H;mean_z[key]=K
            c0=[];c1=[];c2=[]
            for u,w in zip(h,k):
                c0.append(comm(u,comm(u,H)))
                c1.append(add(add(comm(w,comm(u,H)),comm(u,comm(w,H))),comm(u,comm(u,K))))
                c2.append(add(add(comm(u,comm(w,K)),comm(w,comm(u,K))),comm(w,comm(w,H))))
            d0[key]=sc(vmean(c0),Q(1,12));d1[key]=sc(vmean(c1),Q(1,12));d2[key]=sc(vmean(c2),Q(1,12))
    return mean_v,mean_z,d0,d1,d2

def inner_curls(a,b):return sum(vdot(a[k],b[k]) for k in a)

def quartic_vertex(v,q):
    """Actual degree-four action difference at fixed coarse q (SU2)."""
    C,_,delta,_,_=pivot_jets(v,v)
    section_q=section({k:add(q[k],sc(C[k],-1)) for k in q})
    Dv=fine_curl({k:add(v[k],section_q[k]) for k in v})
    return inner_curls(Dv,fine_curl(section(delta)))

def half_hessian_vertex(v,q,z):
    """Exactly 1/2 D_v^2 of the quartic chart difference in direction z."""
    C,Cz,_,d1,d2=pivot_jets(v,z)
    sec=section({k:add(q[k],sc(C[k],-1)) for k in q})
    secz=section({k:sc(Cz[k],-1) for k in q})
    F=fine_curl({k:add(v[k],sec[k]) for k in v})
    dF=fine_curl({k:add(z[k],secz[k]) for k in v})
    return inner_curls(F,fine_curl(section(d2)))+inner_curls(dF,fine_curl(section(d1)))

def main():
    start=monotonic(); checks=0; nonzero=0
    sites=list(product(range(4),repeat=D)); coarse=list(product(range(2),repeat=D))
    V={(x,a):series(rel(root(x),parity(x),a)) for x in sites for a in range(D)}
    WE={};WI={};delta={}
    for b in coarse:
        for a in range(D):
            rows=paths(b,a,V)
            assert len(rows)==16;checks+=1
            if all(l==I and r==I for l,r in rows): e=i=(Z,)*(N+1)
            else: e=solve(rows,False);i=solve(rows,True);checks+=2
            hs=[add(l[1],r[1]) for l,r in rows]
            hbar=sc(tuple(sum(x[k] for x in hs) for k in range(4)),Q(1,16))
            d=sc(tuple(sum(comm(h,comm(h,hbar))[k] for h in hs) for k in range(4)),Q(1,192))
            assert i[:3]==e[:3];checks+=3
            assert add(i[3],sc(e[3],-1))==d;checks+=1
            WE[b,a]=exp(e);WI[b,a]=exp(i);delta[b,a]=d
            nonzero+=bool(any(d))
    assert nonzero>0;checks+=1
    UE={};UI={}
    for x in sites:
        for a in range(D):
            b=root(x); cross=parity(x)[a]==1
            UE[x,a]=pm(V[x,a],WE[b,a]) if cross else V[x,a]
            UI[x,a]=pm(V[x,a],WI[b,a]) if cross else V[x,a]
            assert UE[x,a][:3]==UI[x,a][:3];checks+=3
    assert len(UE)==1024
    quartic=Q(0);nzfaces=0
    for x in sites:
        for a in range(D):
            for b in range(a+1,D):
                y=step(x,a,4);z=step(x,b,4)
                pe=chain(UE[x,a],UE[y,b],conj(UE[z,a]),conj(UE[x,b]))
                pi=chain(UI[x,a],UI[y,b],conj(UI[z,a]),conj(UI[x,b]))
                assert pe[:3]==pi[:3];checks+=3
                diff=add(pi[3],sc(pe[3],-1))
                # For unit quaternions 1-Re U=||U-1||^2/2.  Since
                # U_i-U_e starts at degree 3, coefficient at degree 4
                # is exactly the inner product of degree 1 and delta 3.
                expected=Z
                for p,c,sign in ((x,a,1),(y,b,1),(z,a,-1),(x,b,-1)):
                    if parity(p)[c]==1:expected=add(expected,sc(delta[root(p),c],sign))
                assert diff==expected;checks+=1
                d4=vdot(pe[1],diff)
                # Independent polarization of the squared norm expression.
                square_e=vdot(pe[1],pe[3])+vdot(pe[2],pe[2])/2
                square_i=vdot(pi[1],pi[3])+vdot(pi[2],pi[2])/2
                assert square_i-square_e==d4;checks+=1
                quartic+=d4;nzfaces+=bool(d4)
    assert nzfaces>0 and quartic!=0;checks+=1
    v={k:val[1] for k,val in V.items()}
    q={k:Z for k in WE}
    assert quartic_vertex(v,q)==quartic;checks+=1
    # Two actual coarse backgrounds; two independent relative directions.
    for fixture in range(2):
        q={k:(Q(0),Q((k[1]+fixture)%3-1,9),Q(0),Q((sum(k[0])+fixture)%3-1,11)) for k in WE}
        z={k:(Z if val==Z else (Q(0),val[3],-val[1],val[2])) for k,val in v.items()}
        if fixture: z={k:sc(val,Q(1,2)) for k,val in z.items()}
        def at(t): return quartic_vertex({k:add(v[k],sc(z[k],t)) for k in v},q)
        exact=(16*(at(1)+at(-1))-at(2)-at(-2)-30*at(0))/24
        assert exact==half_hessian_vertex(v,q,z);checks+=1
        print('actual quartic half-Hessian fixture',fixture,exact)
    print('native coarse pivots',len(WE),'nonzero cubic differences',nonzero)
    print('fine links',len(UE),'plaquettes',6*len(sites),'nonzero quartic differences',nzfaces)
    print('exact quartic action difference',quartic)
    print('PASS',checks,'counted exact assertions; seconds',round(monotonic()-start,3))
if __name__=='__main__':main()
