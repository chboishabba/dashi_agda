"""Native averaged curl projector and Wilson quartic colour contribution."""
from itertools import product, combinations
from collections import defaultdict
import numpy as np
import sympy as S
axes=range(4); offsets=list(product((0,1),repeat=4)); planes=list(combinations(axes,2))
def step(x,i): return tuple(v+(j==i) for j,v in enumerate(x))
def label(x,i): return tuple(v//2 for v in x),tuple(v%2 for v in x),i
def tree(p,i): return p[i]==0 and all(p[j]==0 for j in range(i+1,4))
def selected(p,i): return p[i]==1 and all(p[j]==0 for j in axes if j!=i)
free=[(p,i) for p in offsets for i in axes if not tree(p,i) and not selected(p,i)]
ids={v:k for k,v in enumerate(free)}
C=[]
for i in axes:
    row=defaultdict(int)
    for p in offsets:
        for x in (p,step(p,i)):
            r,z,j=label(x,i)
            if (z,j) in ids: row[ids[z,j],r]+=1
    C.append(row)
A=[]; J=[]
for p in offsets:
    for i,j in planes:
        f=defaultdict(int); w=defaultdict(int)
        for x,k,sgn in ((p,i,1),(step(p,i),j,1),(step(p,j),i,-1),(p,j,-1)):
            r,z,k=label(x,k)
            if (z,k) in ids: f[ids[z,k],r]+=16*sgn
            if z[k]==1: w[k,r]+=sgn
        for (k,r),v in w.items():
            for (l,s),u in C[k].items(): f[l,tuple(a+b for a,b in zip(r,s))]-=v*u
        A.append({k:v for k,v in f.items() if v});J.append({k:v for k,v in w.items() if v})
def sym(rows,n,p):
    a=np.zeros((len(rows),n),complex)
    for i,row in enumerate(rows):
        for (j,r),v in row.items(): a[i,j]+=v*np.exp(1j*np.dot(r,p))
    return a

def exact():
    count=0
    for phase in ((0,0,0,0),(1,0,0,0),(1,1,1,1)):
        a=S.zeros(96,45)
        for i,row in enumerate(A):
            for (j,r),v in row.items(): a[i,j]+=v*(-1)**sum(x*y for x,y in zip(r,phase))
        h=a.T*a;g=h.inv(method='DM');assert h*g==S.eye(45);count+=1
        ag=a*g;diag=[(ag[i,:]*a[i,:].T)[0] for i in range(96)]
        assert sum(diag)==45;count+=1
        assert all(0<=x<=1 for x in diag);count+=96
        assert sum(diag)/96==S.Rational(15,32);count+=1
    print('EXACT',count,'PASS; trace rank 45 / 96 = 15/32',flush=True)

def numerical():
    total=np.zeros(96); count=0; M=4
    for q in product(range(M),repeat=4):
        p=2*np.pi*np.array(q)/M;a=sym(A,45,p)/16
        diag=np.real(np.sum((a@np.linalg.inv(a.conj().T@a))*a.conj(),axis=1))
        assert abs(sum(diag)-45)<1e-10;count+=1;total+=diag/M**4
    print('orientation variance means',total.reshape(16,6).mean(axis=0),flush=True)
    for t in (0.02,0.01,0.005):
        vals=[]
        for idx,(i,j) in enumerate(planes):
            p=np.zeros(4);p[i]=t;a=sym(A,45,p)/16;w=sym(J,4,p)[:,j]
            y=w-a@np.linalg.solve(a.conj().T@a,a.conj().T@w)
            target=np.zeros((16,6),complex);target[:,idx]=1j/4
            err=np.max(np.abs(y.reshape(16,6)/t-target))
            assert err<2*t;count+=1
            vals.append(np.sum(total*abs(y/t)**2))
        avg=sum(vals)/6;assert abs(avg-15/32)<2*t;count+=1
        print('t',t,'orientation averaged direct variance factor',avg,flush=True)
    print('NUMERICAL',count,'PASS; direct representation coefficient limit -15/128 times C_R',flush=True)
if __name__=='__main__': exact();numerical()
