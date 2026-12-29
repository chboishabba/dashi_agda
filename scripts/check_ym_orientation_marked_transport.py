#!/usr/bin/env python3
"""Exact original dyadic sign-node orientation response and nested rank drift."""
from itertools import product, combinations
import sympy as S

axes=range(4); offsets=list(product((0,1),repeat=4)); planes=list(combinations(axes,2))
def step(x,i): return tuple(a+(k==i) for k,a in enumerate(x))
def free(p,i): return not(p[i]==0 and all(p[k]==0 for k in range(i+1,4)) or p[i]==1 and all(p[k]==0 for k in axes if k!=i))
ids={v:k for k,v in enumerate((p,i) for p in offsets for i in axes if free(p,i))}

def stencil(phase):
    # Literal original 16-path crossing pivot, integer-scaled by 16.
    def relative(x,i):
        b=tuple(a//2 for a in x); p=tuple(a%2 for a in x); v=S.zeros(1,45)
        if (p,i) in ids:v[0,ids[p,i]]=(-1)**sum(a*t for a,t in zip(b,phase))
        return v
    def link(x,i):
        v=16*relative(x,i)
        if x[i]%2:
            b=tuple(a//2 for a in x)
            for p in offsets:
                y=tuple(2*a+t for a,t in zip(b,p));v-=relative(y,i)+relative(step(y,i),i)
        return v
    return S.Matrix.vstack(*(link(p,i)+link(step(p,i),j)-link(step(p,j),i)-link(p,j) for p,i,j in [(p,i,j) for p in offsets for i,j in planes]))/16

def actual():
    count=0; total=S.zeros(6); dsum=S.zeros(6,1)
    for phase in offsets:
        A=stencil(phase);H=A.T*A;G=H.inv(method='DM');P=A*G*A.T
        assert H*G==S.eye(45);assert P==P.T;assert P*P==P;assert S.trace(P)==45;count+=4
        groups=[list(range(j,96,6)) for j in range(6)]
        d=[sum(P[i,i] for i in g) for g in groups]
        L=S.Matrix(6,6,lambda j,k:(d[j] if j==k else 0)-sum(P[a,b]**2 for a in groups[j] for b in groups[k]))
        total+=L;dsum+=S.Matrix(d)
        assert L==L.T;assert L*S.ones(6,1)==S.zeros(6,1);count+=2
        for i in range(6):
            assert 0<=L[i,i]<=d[i];count+=1
            for j in range(6):
                if i!=j:assert L[i,j]<=0;count+=1
        # Independent weighted-inverse derivative at one orientation per node.
        i=0;E=A[0::6,:];dG=-G*(E.T*E)*G
        for j in range(6):
            assert L[j,i]==(A[j::6,:]*dG*A[j::6,:].T).trace()+(d[j] if j==i else 0);count+=1
        print('node',phase,'diagonal leakage 01',L[0,0],flush=True)
    assert dsum==S.ones(6,1)*120;count+=1
    avg=total/256
    # Do not assume symmetry of the gauge-dependent stencil; test the curl projection.
    for i,j in product(range(6),repeat=2):
        k=0 if i==j else (1 if set(planes[i])&set(planes[j]) else 5)
        assert avg[i,j]==avg[0,k];count+=1
    print('exact sign-grid per-fine-site response: diagonal',avg[0,0],'shared-axis',avg[0,1],'disjoint',avg[0,5],flush=True)
    return count

def nested():
    count=0
    for a,b in product(range(-2,3),repeat=2):
        u=S.Matrix([1,a,b,1]);v=S.Matrix([a,-1,1,-b]);v-=u*(u.dot(v)/u.dot(u))
        if v==S.zeros(4,1):continue
        P=u*u.T/u.dot(u);D=v*v.T/v.dot(v);R=S.eye(4)-P-D
        assert P*D==S.zeros(4);assert R*R==R;count+=2
        for weights in product((-1,0,1),repeat=4):
            W=S.diag(*weights);f=lambda Q:S.trace(Q*W*W-Q*W*Q*W)
            diff=f(P+D)-f(P);gain=S.trace(D*W*R*W*D);loss=S.trace(P*W*D*W*P)
            assert diff==gain-loss;assert gain>=0 and loss>=0;assert abs(diff)<=max(abs(x) for x in weights)**2;count+=3
    for L in [1,2,4,8,16]:
        N=(4*L)**4;d=3*(N//L**4-N//(2*L)**4)
        assert S.Rational(d,N)==S.Rational(45,16*L**4);count+=1
    return count

if __name__=='__main__':print('PASS',actual()+nested(),'exact assertions',flush=True)
