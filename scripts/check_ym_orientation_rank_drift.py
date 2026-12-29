#!/usr/bin/env python3
"""Exact finite orientation drift on original dyadic sign nodes and 4^4 torus."""
from itertools import product, combinations
import sympy as S

axes=range(4); offsets=list(product((0,1),repeat=4)); planes=list(combinations(axes,2))
checks=0
def ck(x):
    global checks
    assert x
    checks+=1

def step(x,i):return tuple(a+(k==i) for k,a in enumerate(x))
def free(p,i):return not(p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
ids={v:k for k,v in enumerate((p,i) for p in offsets for i in axes if free(p,i))}

def stencil(phase):
    def rel(x,i):
        b=tuple(a//2 for a in x);p=tuple(a%2 for a in x);v=S.zeros(1,45)
        if (p,i) in ids:v[0,ids[p,i]]=(-1)**sum(a*t for a,t in zip(b,phase))
        return v
    def link(x,i):
        v=16*rel(x,i)
        if x[i]%2:
            b=tuple(a//2 for a in x)
            for p in offsets:
                y=tuple(2*a+t for a,t in zip(b,p));v-=rel(y,i)+rel(step(y,i),i)
        return v
    return S.Matrix.vstack(*(link(p,i)+link(step(p,i),j)-link(step(p,j),i)-link(p,j) for p in offsets for i,j in planes))/16

def sym(C):
    a,b,c=C[0,0],C[0,1],C[0,5]
    for i,j in product(range(6),repeat=2):ck(C[i,j]==(a if i==j else b if set(planes[i])&set(planes[j]) else c))
    ck(a+4*b+c==0)
    z=S.Symbol('lambda');ck(C.charpoly(z).as_expr().expand()==(z*(z+6*b)**2*(z+4*b+2*c)**3).expand())
    return a,b,c

def actual():
    d1=S.zeros(6,1);L1=S.zeros(6)
    for phase in offsets:
        A=stencil(phase);H=A.T*A;G=H.inv(method='DM');P=A*G*A.T
        ck(H*G==S.eye(45));ck(P==P.T);ck(S.trace(P)==45)
        d=S.Matrix([sum(P[i,i] for i in range(j,96,6)) for j in range(6)])
        C=S.Matrix(6,6,lambda i,j:(d[i] if i==j else 0)-sum(P[a,b]**2 for a in range(i,96,6) for b in range(j,96,6)))
        ck(C==C.T);ck(C*S.ones(6,1)==S.zeros(6,1));d1+=d;L1+=C
        print('first shell',phase,flush=True)
    # L=4 coarse one-site: all exact fine curls lie in the relative space.
    # Fourier projector d wedge; squared entries use |d_i|^2.
    d2=S.zeros(6,1);L2=S.zeros(6)
    for k in product(range(4),repeat=4):
        if not any(k):continue
        a=[(0,2,4,2)[v] for v in k];den=sum(a)
        d=S.Matrix([S.Rational(a[i]+a[j],den) for i,j in planes])
        def sq(i,j):
            if i==j:return d[i]**2
            if not set(planes[i])&set(planes[j]):return S.Integer(0)
            u,v=sorted(set(planes[i])^set(planes[j]))
            return S.Rational(a[u]*a[v],den**2)
        C=S.Matrix(6,6,lambda i,j:(d[i] if i==j else 0)-sq(i,j))
        ck(sum(d)==3);ck(C*S.ones(6,1)==S.zeros(6,1));d2+=d;L2+=C
    ck(d1==S.ones(6,1)*120);ck(d2==S.ones(6,1)*S.Rational(765,6));ck(sum(d2-d1)==45)
    print('actual finite L2 leakage',sym(L1/256),flush=True)
    print('actual finite L4 leakage',sym(L2/256),flush=True)
    diff=(L2-L1)/256;print('actual adjacent leakage',sym(diff),flush=True)
    for w in product((-1,0,1),repeat=6):
        v=S.Matrix(w);bound=S.Rational(45,256)*(max(w)-min(w))**2/4
        ck(abs((v.T*diff*v)[0])<=bound)
    print('actual adjacent trace per orientation',(d2-d1)/256,flush=True)

def nested():
    for a,b in product(range(-2,3),repeat=2):
        u=S.Matrix([1,a,b,1]);v=S.Matrix([a,-1,1,-b]);v-=u*(u.dot(v)/u.dot(u))
        if v==S.zeros(4,1):continue
        P=u*u.T/u.dot(u);D=v*v.T/v.dot(v);R=S.eye(4)-P-D
        for w in product((-1,0,1),repeat=4):
            W=S.diag(*w);f=lambda Q:S.trace(Q*W*W-Q*W*Q*W)
            gain=S.trace(D*W*R*W*D);loss=S.trace(P*W*D*W*P)
            ck(f(P+D)-f(P)==gain-loss)
            ck(abs(gain-loss)<=S.Rational((max(w)-min(w))**2,4))
    A=S.Matrix([[1,0],[1,1],[0,1],[1,-1]])
    for w in product((-1,0,1),repeat=4):
        for l in (S.Rational(-1,3),S.Rational(1,4)):
            W=S.diag(*(1+l*x for x in w))
            P=lambda B:B*(B.T*W*B).inv()*B.T*W
            p=P(A[:,:1]);q=P(A);d=q-p
            ck(d*d==d);ck(S.trace(d)==1);ck(all(0<=d[i,i]<=1 for i in range(4)))
    print('nested controls complete',flush=True)

if __name__=='__main__':
    actual();nested();print(checks,'exact assertions PASS',flush=True)
