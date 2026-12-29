from itertools import product
from random import Random
from fractions import Fraction as F
from collections import Counter
import numpy as np
r=Random(71); counts=Counter()
def rr(rows,n):
    a=np.array(rows,dtype=np.int64).reshape((-1,n))%3 if n else np.empty((len(rows),0),dtype=np.int64)
    i=0; piv=[]
    for j in range(n):
        k=np.flatnonzero(a[i:,j]);
        if not len(k):continue
        k=int(k[0])+i;a[[i,k]]=a[[k,i]];a[i]=(a[i]*a[i,j])%3
        v=a[:,j].copy();v[i]=0;a=(a-v[:,None]*a[i])%3;piv.append(j);i+=1
        if i==len(a):break
    return a[:i],piv

def orth(A,n):
    B,p=rr(A,n); q=[j for j in range(n) if j not in p]; out=np.zeros((len(q),n),dtype=np.int64)
    for i,j in enumerate(q):
        out[i,j]=1;out[i,p]=-B[:,j]%3
    return out

def meet(A,B,n):return rr(orth(np.concatenate([orth(A,n),orth(B,n)]),n),n)[0]
def coords(A,B,n):
    _,p=rr(B,n);C=A[:,p];assert np.array_equal(C@B%3,A%3);return C

def val(M,z):return tuple(int(x) for x in M@np.array(z,dtype=np.int64)%3)

# H15: boundary code on span(R) intersect span(complement); count and one original witness.
def acquire(rows,offsets,n):
    m=len(rows);rows=np.array(rows,dtype=np.int64).reshape((m,n));peak=0;visits=0
    def node(lo,hi):
        nonlocal peak,visits
        U,_=rr(rows[lo:hi],n); O,_=rr(np.concatenate([rows[:lo],rows[hi:]]),n);D=meet(U,O,n);peak=max(peak,len(D))
        if hi-lo==1:
            tab={};C=coords(D,U,n);L=coords(rows[lo:hi],U,n)
            for z in product(range(3),repeat=len(U)):
                visits+=1
                if (offsets[lo]+val(L,z)[0])%3==2:continue
                key=val(C,z);tab[key]=(tab.get(key,(0,None))[0]+1,[val(L,z)[0]])
            return D,tab
        mid=(lo+hi)//2;A,X=node(lo,mid);B,Y=node(mid,hi);S=meet(A,B,n);Ca=coords(S,A,n);Cb=coords(S,B,n)
        R,p=rr(np.concatenate([A,B]),n); assert len(R)==len(A)+len(B)-len(S)
        raw=np.concatenate([A,B]);selected=[];ids=[]
        for i,row in enumerate(raw):
            if len(rr(selected+[row],n)[0])>len(selected):selected.append(row);ids.append(i)
        if len(selected):
            Z=np.array(selected);Zr,p=rr(Z,n);T=Z[:,p];aug=np.concatenate([T.T,np.eye(len(T),dtype=np.int64)],axis=1)
            ar,_=rr(aug,2*len(T));assert np.array_equal(ar[:,:len(T)],np.eye(len(T),dtype=np.int64))
            C=D[:,p]@ar[:,len(T):].T%3;assert np.array_equal(C@Z%3,D)
        else:C=np.zeros((len(D),0),dtype=np.int64)
        tab={};index={}
        for y,(ny,wy) in Y.items():index.setdefault(val(Cb,y),[]).append((y,ny,wy))
        for x,(nx,wx) in X.items():
            for y,ny,wy in index.get(val(Ca,x),[]):
                visits+=1;joined=x+y; key=val(C,[joined[i] for i in ids]);tab[key]=(tab.get(key,(0,None))[0]+nx*ny,wx+wy)
        return D,tab
    D,tab=node(0,m);assert not len(D);count,wit=tab.get((),(0,None))
    if count:
        assert wit is not None and all((p+v)%3!=2 for p,v in zip(offsets,wit));assert len(rr(np.column_stack([rows,wit]),n+1)[0])==len(rr(rows,n)[0])
        sol,piv=rr(np.column_stack([rows,wit]),n+1); t=np.zeros(n,dtype=np.int64);t[piv]=sol[:,-1];assert np.array_equal(rows@t%3,np.array(wit))
    return count,peak,visits

for _ in range(180):
    n=r.randrange(1,5);rows=[tuple(int(i==j) for j in range(n)) for i in range(n)]+[tuple(r.randrange(3) for j in range(n)) for i in range(r.randrange(1,7))];r.shuffle(rows);p=[r.randrange(3) for _ in rows]
    expected=sum(all((a+sum(u*v for u,v in zip(row,t)))%3!=2 for a,row in zip(p,rows)) for t in product(range(3),repeat=n));c,peak,visits=acquire(rows,p,n);assert c==expected;counts['guard_seam_oracles']+=1;counts['guard_witnesses']+=bool(c)
# Connected rank-n path: Boolean independent sets, exact count Fibonacci(n+2).
for n in [8,16,32,64,96]:
    rows=[]
    for i in range(n):
        rows.append([int(j==i) for j in range(n)])
        if i+1<n:rows.append([int(j in (i,i+1)) for j in range(n)])
    a,b=1,2
    for i in range(1,n):a,b=b,a+b
    c,peak,visits=acquire(rows,[0]*len(rows),n);assert c==b;assert peak<=2;print('connected',n,c,peak,visits,flush=True);counts['connected_path']+=1
# NS: exact best dyadic refinement for a leaf budget, compared to all tree partitions.
def partitions(lo,hi):
    yield [(lo,hi)]
    if hi-lo>1:
        mid=(lo+hi)//2
        for a in partitions(lo,mid):
            for b in partitions(mid,hi):yield a+b
for _ in range(250):
    w=[F(r.randrange(5)) for i in range(8)];f=[F(r.randrange(11),10) for i in w]
    def loss(a,b):
        mass=sum(w[a:b]);mu=sum(x*y for x,y in zip(w[a:b],f[a:b]))/mass if mass else 0
        return sum(x*(y-mu)**2 for x,y in zip(w[a:b],f[a:b]))
    def opt(a,b):
        d={1:loss(a,b)}
        if b-a>1:
            m=(a+b)//2
            for i,x in opt(a,m).items():
                for j,y in opt(m,b).items():d[i+j]=min(d.get(i+j,x+y),x+y)
        return d
    d=opt(0,8); ps=list(partitions(0,8));assert all(v==min(sum(loss(a,b) for a,b in p) for p in ps if len(p)==k) for k,v in d.items());counts['energy_tree']+=1
# YM witness-specific nested leakage: detail vectors orthogonal, transported leaks need not be.
for _ in range(300):
    n=8; C=[[F(0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i,n):C[i][j]=C[j][i]=F(r.randrange(-4,5),7)
    x=[F(r.randrange(-9,10),3) for i in range(n)];p=lambda v,k:[v[i] if i<k else F(0) for i in range(n)];sub=lambda a,b:[u-v for u,v in zip(a,b)];mv=lambda v:[sum(a*b for a,b in zip(row,v)) for row in C];dot=lambda a,b:sum(u*v for u,v in zip(a,b));n2=lambda v:dot(v,v)
    bands=[sub(p(x,j+2),p(x,j)) for j in range(2,n,2)];leaks=[p(mv(v),2) for v in bands];g=p(mv(sub(x,p(x,2))),2);assert g==[sum(v[i] for v in leaks) for i in range(n)];assert n2(g)==sum(dot(a,b) for a in leaks for b in leaks);assert n2(g)<=len(leaks)*sum(n2(a) for a in leaks);assert n2(p(mv(x),2))<=n2(mv(x))
    v=p(x,2);Cv=mv(v)
    for k in (2,4,6,8):
        partial=dot(Cv,p(x,k));tail=dot(v,mv(x))-partial;assert tail==dot(sub(Cv,p(Cv,k)),sub(x,p(x,k)));assert tail**2<=n2(sub(Cv,p(Cv,k)))*n2(sub(x,p(x,k)))
    counts['weighted_witness']+=1
# Finite metric repair: two independent original linear readouts, sequential vs batch.
for _ in range(250):
    w=[F(r.randrange(1,7)) for _ in range(4)];a=[F(r.randrange(-4,5)) for _ in w];b=[F(r.randrange(-4,5)) for _ in w];s,t=[F(r.randrange(-7,8)) for _ in range(2)]
    ip=lambda a,b:sum(u*v/m for u,v,m in zip(a,b,w));A,B,D=ip(a,a),ip(a,b),ip(b,b)
    if A*D==B*B:continue
    k=D-B*B/A;cost=s*s/A+(t-B*s/A)**2/k;direct=(D*s*s-2*B*s*t+A*t*t)/(A*D-B*B);assert cost==direct;counts['metric_batch']+=1
# Literal relative trace: cubic shift and nondegenerate dual pairing.
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def mul(x,y):a,b=x;c,d=y;return(a*c-b*d,a*d+b*c-b*d)
def rot(x,k):
    for _ in range(k%3):x=(-x[1],x[0]-x[1])
    return x
def pm(x,y):
    L=len(x);out=[(0,0)]*L
    for i,a in enumerate(x):
        for j,b in enumerate(y):q,k=divmod(i+j,L);out[k]=add(out[k],rot(mul(a,b),q))
    return out
def scale(x,k):return [(a*k,b*k) for a,b in x]
def plus(x,y):return list(map(add,x,y))
def cube(x):return pm(pm(x,x),x)
for _ in range(250):
    L=3**r.randrange(1,4);h=[(r.randrange(-2,3),r.randrange(-2,3)) for i in range(L)];x=[(r.randrange(-2,3),r.randrange(-2,3)) for i in range(L)]
    diff=lambda k:plus(cube(plus(scale(x,k),h)),scale(cube(scale(x,k)),-1))[::3]
    assert plus(plus(diff(1),diff(-1)),scale(diff(0),-2))==scale(pm(pm(x,x),h)[::3],6)
    if any(v!=(0,0) for v in h):
        j=next(i for i,v in enumerate(h) if v!=(0,0)); d=[(0,0)]*L;d[(-j)%3]=(1,0);assert any(v!=(0,0) for v in pm(h,d)[::3])
    counts['cubic_observer']+=1
print(dict(counts));print('fixtures',sum(v for k,v in counts.items() if k!='guard_witnesses'))
