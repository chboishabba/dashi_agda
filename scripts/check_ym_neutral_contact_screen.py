"""Exact three-fibre shared-boundary orbit and signed Schur screening.
Finite rational controls, including a raw SU(2) Wilson orbit; not a
conditional boundary marginal integration or physical attenuation test.
"""
from itertools import product, combinations
from random import Random
import sympy as s

G=list(product((0,1),repeat=3)); O=[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
ONE=(1,0,0,0)
def chi(k,g):return (-1)**sum(a*b for a,b in zip(k,g))
def comp(g):return tuple(1-v for v in g)
def hat(f,k):return sum(f[g]*chi(k,g) for g in G)/8
def adjoint(a):return (a[0],-a[1],-a[2],-a[3])
def mul(a,b):
    w,x,y,z=a;v,i,j,k=b
    return (w*v-x*i-y*j-z*k,w*i+x*v+y*k-z*j,w*j-x*k+y*v+z*i,w*k+x*j-y*i+z*v)
def qprod(xs):
    a=ONE
    for b in xs:a=mul(a,b)
    return a

def orbit(w,x,y):
    n=0
    def eq(a,b):
        nonlocal n
        assert a==b,(a,b);n+=1
    r={g:8*w[g]/sum(w.values()) for g in G}
    for g in G:
        eq(r[g],r[comp(g)]);eq(x[g],-x[comp(g)]);eq(y[g],-y[comp(g)])
    m={g:(x[g]+y[g])/2 for g in G};d={g:x[g]-y[g] for g in G}
    R=s.Matrix([[hat(r,tuple(a^b for a,b in zip(k,l))) for l in O] for k in O]);A=R[:3,:3];v=R[:3,3];sigma=1-(v.T*A.inv()*v)[0]
    assert 0<sigma<=1;n+=1
    assert 0<A.det()<=1;n+=1
    eq(sigma,8/sum(1/r[g] for g in G))
    eq(sigma,1/R.inv()[3,3])
    def b(f):return s.Matrix([hat({g:r[g]*f[g] for g in G},k) for k in O])
    bm,bd,bx,by=map(b,(m,d,x,y))
    def inn(f,h):return sum(r[g]*f[g]*h[g] for g in G)/8
    def split(b):
        z=b[3]-(v.T*A.inv()*b[:3,0])[0]
        base=(b[:3,0].T*A.inv()*b[:3,0])[0];total=base+z*z/sigma
        eq(total,(b.T*R.inv()*b)[0]);eq(A.det()*z,A.det()*b[3]-(v.T*A.adjugate()*b[:3,0])[0])
        assert (A.det()*z)**2<=total;n_nonlocal[0]+=1
        return base,z*z/sigma,z
    n_nonlocal=[0]
    ms,mt,mz=split(bm);ds,dt,dz=split(bd)
    eq(ms+mt,inn(m,m));eq(ds+dt,inn(d,d));eq((bx.T*R.inv()*by)[0],inn(x,y))
    eq(dz,sigma*hat(d,O[-1]));eq(mz,sigma*hat(m,O[-1]))
    eq(dt,sigma*hat(d,O[-1])**2);eq(mt,sigma*hat(m,O[-1])**2)
    eq(sigma*sum(w.values())/8,8/sum(1/w[g] for g in G))
    for delta in (s.Rational(1,10),s.Rational(1,2),s.Rational(2)):
        eq(inn(d,d)-delta*inn(x,y),(1+delta/4)*(ds+dt)-delta*(ms+mt))
    for k in G:
        if sum(k)%2: eq(hat(r,k),0)
        else: eq(hat({g:r[g]*d[g] for g in G},k),0)
    return n+n_nonlocal[0],(ds,dt,dz,sigma)

def raw_wilson():
    N=4;sites=list(product(range(N),repeat=4));e0=(0,0,0,0)
    def step(x,k):return tuple((v+(j==k))%N for j,v in enumerate(x))
    e1=step(e0,1);e2=step(e1,2);e3=step(e2,3);e4=step(step(e0,2),3);e5=step(e0,3)
    # Three positive and three negative links of a spatial hexagonal loop.
    loop=[(e0,1,1),(e1,2,1),(e2,3,1),(e4,1,-1),(e5,2,-1),(e0,3,-1)]
    A={};B={(e0,1):(0,1,0,0),(e1,2):(0,0,1,0),(e2,3):(0,0,0,1)}
    def get(U,x,i):return U.get((x,i),ONE)
    def action(U):
        return sum(1-qprod([get(U,x,i),get(U,step(x,i),j),adjoint(get(U,step(x,j),i)),adjoint(get(U,x,j))])[0]
                   for x in sites for i,j in combinations(range(4),2))
    def mark(U):return qprod([get(U,x,i) if sign==1 else adjoint(get(U,x,i)) for x,i,sign in loop])[0]
    w={};x={};y={};n=0
    for g in G:
        U={k:q for k,q in B.items() if g[k[1]-1]};V={k:q for k,q in B.items() if not g[k[1]-1]}
        w[g]=s.Rational(2)**(-action(U)-action(V));x[g]=s.Integer(mark(U)-mark(V));y[g]=s.Integer(0)
    z,res=orbit(w,x,y);n+=z
    assert res[1]>0;n+=1
    print('raw Wilson orientation orbit weights relative to 000:',[w[g]/w[G[0]] for g in G]);print('raw hexagon difference:',list(x.values()));print('singleton, triple loss, triple residual, pivot:',res)
    return n

def main():
    rng=Random(369);n=0
    for _ in range(128):
        w={};x={};y={}
        for g in G[:4]:
            w[g]=w[comp(g)]=s.Rational(rng.randint(1,20),rng.randint(1,20));x[g]=s.Rational(rng.randint(-9,9),rng.randint(1,9));y[g]=s.Rational(rng.randint(-9,9),rng.randint(1,9));x[comp(g)]=-x[g];y[comp(g)]=-y[g]
        z,_=orbit(w,x,y);n+=z
    w={g:s.Integer(1) for g in G};x={g:s.Integer(chi(O[-1],g)) for g in G};y={g:s.Integer(0) for g in G};z,r=orbit(w,x,y);n+=z;assert r[:2]==(0,1);n+=1
    # Pure collective common mode with NO temporal loss (negative control).
    z,r=orbit(w,x,x);n+=z;assert r[:2]==(0,0);n+=1
    z=raw_wilson();n+=z
    print('PASS',n,'exact rational/integer controls')
if __name__=='__main__':main()
