#!/usr/bin/env python3
"""Exact finite jet Galerkin reopening. Flat dyadic stencil, not nonlinear loop integration."""
from itertools import product, combinations
import sympy as S

# Multivariate ordinary Taylor coefficients, no factorials.
I=[(i,n-i) for n in range(4) for i in range(n+1)]
Z=(0,0)
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def le(a,b): return all(x<=y for x,y in zip(a,b))
def jets(A,b):
    G=A[Z].inv(method='DM'); x={}
    for a in I:
        r=b.get(a,S.zeros(A[Z].rows,1))
        for c,M in A.items():
            if c!=Z and le(c,a): r=r-M*x[sub(a,c)]
        x[a]=G*r
    q={a:sum((b[c].dot(x[sub(a,c)]) for c in b if le(c,a)),S.S(0)) for a in I}
    return x,q

def basis(vs):
    cols=S.Matrix.hstack(*vs).columnspace(); return S.Matrix.hstack(*cols) if cols else S.zeros(vs[0].rows,0)
def reduce(A,b,V): return {a:V.T*M*V for a,M in A.items()},{a:V.T*v for a,v in b.items()}
def check(A,b):
    x,q=jets(A,b); V=basis([x[Z],x[1,0],x[0,1]])
    ar,br=reduce(A,b,V); y,s=jets(ar,br)
    assert all(V*y[a]==x[a] for a in I if sum(a)<=1)
    assert q==s
    # One direction only: missing transverse source response reopens.
    W=basis([x[Z],x[1,0]])
    aw,bw=reduce(A,b,W); z,u=jets(aw,bw)
    e=x[0,1]-W*z[0,1]
    assert q[0,2]-u[0,2]==e.dot(A[Z]*e)
    assert q[0,2]>=u[0,2]
    return len(I)+3+2, V.cols, W.cols, e!=S.zeros(e.rows,1)

# Same original averaged chart linear stencil as check_ym_bloch_local.Stencil.
# Integer-scaled curl: each crossing pivot subtracts the average of 16 paths.
axes=range(4); offsets=list(product((0,1),repeat=4))
def step(x,i): return tuple(a+(k==i) for k,a in enumerate(x))
def free(p,i): return not (p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
ids={v:k for k,v in enumerate((p,i) for p in offsets for i in axes if free(p,i))}
def stencil(phase):
    def rel(x,i):
        b=tuple(a//2 for a in x); p=tuple(a%2 for a in x); v=S.zeros(1,45)
        if (p,i) in ids:v[0,ids[p,i]]=(-1)**sum(a*t for a,t in zip(b,phase))
        return v
    def link(x,i):
        v=16*rel(x,i)
        if x[i]%2:
            b=tuple(a//2 for a in x)
            for p in offsets:
                y=tuple(2*a+t for a,t in zip(b,p));v-=rel(y,i)+rel(step(y,i),i)
        return v
    def coarse(x,i,mu,nu):
        if x[i]%2 and i==nu: return x[mu]//2
        return 0
    faces=[(p,i,j) for p in offsets for i,j in combinations(axes,2)]
    A=S.Matrix.vstack(*(link(p,i)+link(step(p,i),j)-link(step(p,j),i)-link(p,j) for p,i,j in faces))/16
    B1=S.Matrix([[coarse(p,i,mu,nu)+coarse(step(p,i),j,mu,nu)-coarse(step(p,j),i,mu,nu)-coarse(p,j,mu,nu) for mu in axes for nu in axes if mu!=nu] for p,i,j in faces])
    return A,B1,faces

def actual():
    count=0; rows=[]
    for phase in [(0,0,0,0),(1,0,0,0),(0,1,1,0),(1,1,1,1)]:
        A,Y,faces=stencil(phase);H=A.T*A;G=H.inv(method='DM');assert H*G==S.eye(45);count+=1
        if phase==(0,0,0,0):
            V=G*A.T*Y;F=Y-A*V
            for c,(mu,nu) in enumerate((i,j) for i in axes for j in axes if i!=j):
                exp=S.Matrix([S.Rational(1 if mu<nu else -1,4) if (i,j)==tuple(sorted((mu,nu))) else 0 for p,i,j in faces]);assert F[:,c]==exp;count+=96
            print('actual 12 transverse stationary jets rank',V.rank(),flush=True)
        # Two local plaquette weight tilts of the exact flat quadratic source.
        # These are NOT the full nonlinear adjoint external vertices.
        D=S.diag(*[p[0]+(i==0) for p,i,j in faces]);E=S.diag(*[p[1]+(j==2) for p,i,j in faces]);y=Y[:,0]
        M={Z:H,(1,0):A.T*D*A,(0,1):A.T*E*A};b={Z:A.T*y,(1,0):A.T*D*y,(0,1):A.T*E*y}
        n,r,w,opens=check(M,b);count+=n;rows.append((phase,r,w,opens));print('actual flat weighted source',rows[-1],flush=True)
    assert any(x[-1] for x in rows);count+=1
    return count

def small():
    n=0; reopens=0
    for a,b,c in product(range(-1,2),repeat=3):
        R=S.Matrix([[2,a,b],[0,2,c],[0,0,2]]);H=R.T*R
        A={Z:H,(1,0):S.Matrix([[1,1,0],[1,0,0],[0,0,-1]]),(0,1):S.Matrix([[0,0,1],[0,1,0],[1,0,0]]),(1,1):S.eye(3),(2,0):S.diag(2,1,0)}
        v={Z:S.Matrix([1,0,0]),(1,0):S.Matrix([0,1,0]),(0,1):S.Matrix([0,0,1]),(2,1):S.Matrix([a,b,c])}
        k,r,w,o=check(A,v);n+=k;reopens+=int(o)
    assert reopens>0;n+=1
    print('small source families with reopened direction',reopens,flush=True);return n
if __name__=='__main__': print('PASS',small()+actual(),'exact assertions',flush=True)
