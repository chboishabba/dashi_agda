#!/usr/bin/env python3
"""Exact GF(3) basis acquisition. No fine-state enumeration in acquire()."""
import numpy as np
from itertools import product

def mat(rows,n): return np.asarray(rows,dtype=np.int64).reshape(-1,n)%3

def rref(A,n):
    A=mat(A,n).copy(); p=[]; i=0
    for j in range(n):
        k=next((k for k in range(i,len(A)) if A[k,j]),None)
        if k is None: continue
        A[[i,k]]=A[[k,i]]; A[i]=A[i]*int(A[i,j])%3
        v=A[:,j].copy();v[i]=0;A=(A-v[:,None]*A[i])%3
        p.append(j);i+=1
        if i==len(A):break
    return A[:i],p

def null(A,n):
    R,p=rref(A,n);free=[j for j in range(n) if j not in p];B=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):
        B[i,j]=1
        for k,t in enumerate(p):B[i,t]=-R[k,j]%3
    return B

def stack(A,B):return np.concatenate((A,B),axis=0)

def acquire(dims,edges,obs):
    R=[rref(A,n)[0] for A,n in zip(obs,dims)]; history=[tuple(map(len,R))]
    while True:
        accum=[a.copy() for a in R]
        K=[null(a,n) for a,n in zip(R,dims)]
        for c,d,T,b in edges:
            accum[c]=stack(accum[c],R[d]@T%3)
            accum[d]=stack(accum[d],null(K[c]@T.T%3,dims[d]))
        new=[rref(A,n)[0] for A,n in zip(accum,dims)]
        assert all(len(a)>=len(b) for a,b in zip(new,R))
        if all(np.array_equal(a,b) for a,b in zip(new,R)):return R,history
        assert sum(map(len,new))>sum(map(len,R));R=new;history.append(tuple(map(len,R)))

def span(B,n):return {tuple(np.array(a,dtype=np.int64)@B%3) for a in product(range(3),repeat=len(B))}
def subs(n):
    unique={}
    for v in product(range(3),repeat=n*n):
        B=rref(np.array(v).reshape(n,n),n)[0];unique[tuple(map(tuple,B))]=B
    return list(unique.values())

def valid(K,edges,obs):
    return all(not np.any(B@O.T%3) for B,O in zip(K,obs)) and all(
        np.array_equal(rref(K[c]@T.T%3,T.shape[0])[0],rref(K[d],T.shape[0])[0]) for c,d,T,b in edges)

def code(R,x):return tuple(R@x%3)

def check_lift(dims,edges,R):
    states=[list(map(np.array,product(range(3),repeat=n))) for n in dims]
    for c,d,T,b in edges:
        graph={ (code(R[c],x),tuple((T@x+b)%3)) for x in states[c] }
        for x in states[c]:
            for y in states[d]:
                if code(R[d],(T@x+b)%3)==code(R[d],y):
                    assert (code(R[c],x),tuple(y)) in graph

# Exhaustive one-edge 2D matrices and all initial observation row spaces.
S=subs(2);assert len(S)==6
cases=lifts=0
for v in product(range(3),repeat=4):
    T=np.array(v).reshape(2,2);edges=[(0,1,T,np.array([1,2]))]
    for O,P in product(S,repeat=2):
        R,h=acquire([2,2],edges,[O,P]);K=[null(r,2) for r in R]
        assert valid(K,edges,[O,P]);k=[span(b,2) for b in K]
        for a,b in product(S,repeat=2):
            if valid([a,b],edges,[O,P]):assert span(a,2)<=k[0] and span(b,2)<=k[1]
        check_lift([2,2],edges,R);cases+=1
print('PASS exhaustive affine quotient cases',cases,flush=True)
# Multiedge and loop controls: independently enumerate all subspace families.
rng=np.random.default_rng(369)
for _ in range(250):
    edges=[(c,d,rng.integers(0,3,(2,2)),rng.integers(0,3,2)) for c,d in [(0,1),(1,2),(2,0),(0,2)]]
    O=[S[i] for i in rng.integers(0,len(S),3)];R,h=acquire([2]*3,edges,O);K=[null(r,2) for r in R];assert valid(K,edges,O)
    k=[span(b,2) for b in K]
    for q in product(S,repeat=3):
        if valid(q,edges,O):assert all(span(b,2)<=a for b,a in zip(q,k))
    check_lift([2]*3,edges,R)
print('PASS 250 multi-edge affine networks',flush=True)
# High-dimensional implicit case: hidden rank 95 is retained by invertible
# hidden transport; one rank-losing seam forces one further visible row.
n=96;I=np.eye(n,dtype=np.int64);O=[I[:1],I[:1]]
T=I.copy();T[1,1]=0
for edges,expected in [([(0,1,I,np.zeros(n,dtype=np.int64)),(1,0,I,np.zeros(n,dtype=np.int64))],(1,1)), ([(0,1,T,np.zeros(n,dtype=np.int64)),(1,0,I,np.zeros(n,dtype=np.int64))],(2,2))]:
    R,h=acquire([n,n],edges,O);assert tuple(map(len,R))==expected;assert valid([null(r,n) for r in R],edges,O)
    print('implicit 96-trit ranks',h,'classes',tuple(3**r for r in expected),flush=True)
# Linear scope boundary: constant affine map 0, constant initial observer;
# arbitrary stable blocks {0},{1,2} are coarser than affine singleton codes.
R,h=acquire([1],[(0,0,np.zeros((1,1),dtype=np.int64),np.zeros(1,dtype=np.int64))],[np.zeros((0,1),dtype=np.int64)])
assert len(R[0])==1
print('PASS nonlinear two-class counterexample to global affine minimality',flush=True)

# Exact greatest packet on affine allowed sets, even without a small quotient.
# A coset is represented by R x = t, with R canonical and full row rank.
def coset(R,t,n):
    R=mat(R,n);t=np.asarray(t,dtype=np.int64).reshape(-1,1)%3
    A,p=rref(np.concatenate((R,t),axis=1),n+1)
    if n in p:return None
    return A[:,:n],A[:,n]

def point(C,n):
    R,t=C;_,p=rref(R,n);x=np.zeros(n,dtype=np.int64);x[p]=t
    return x

def prune_cosets(dims,edges,allowed):
    C=[coset(R,t,n) for (R,t),n in zip(allowed,dims)]
    steps=0
    while all(c is not None for c in C):
        R=[c[0] for c in C];t=[c[1] for c in C]
        A=[r.copy() for r in R];b=[v.copy() for v in t]
        for c,d,T,s in edges:
            A[c]=stack(A[c],R[d]@T%3);b[c]=np.r_[b[c],(t[d]-R[d]@s)%3]
            H=null(null(R[c],dims[c])@T.T%3,dims[d])
            A[d]=stack(A[d],H);b[d]=np.r_[b[d],H@(T@point(C[c],dims[c])+s)%3]
        new=[coset(a,v,n) for a,v,n in zip(A,b,dims)]
        if any(c is None for c in new):return None,steps+1
        if all(np.array_equal(r,R[i]) and np.array_equal(v,t[i]) for i,(r,v) in enumerate(new)):
            return C,steps
        assert sum(len(r) for r,v in new)>sum(map(len,R));C=new;steps+=1
    return None,steps

def explicit_prune(dims,edges,allowed):
    S=[{x for x in product(range(3),repeat=n) if np.all(R@np.array(x)%3==t)} for n,(R,t) in zip(dims,allowed)]
    while all(S):
        N=[s.copy() for s in S]
        for c,d,T,b in edges:
            f=lambda x:tuple((T@np.array(x)+b)%3)
            N[c].intersection_update(x for x in S[c] if f(x) in S[d]);N[d].intersection_update(map(f,S[c]))
        if N==S:return S
        S=N
    return None

# Exhaustive one-dimensional affine maps, initial full/singleton sets.
F=[(np.zeros((0,1),dtype=np.int64),np.zeros(0,dtype=np.int64))]+[(np.ones((1,1),dtype=np.int64),np.array([v])) for v in range(3)]
count=0
for a,b,c,d in product(range(3),repeat=4):
    edges=[(0,1,np.array([[a]]),np.array([b])),(1,0,np.array([[c]]),np.array([d]))]
    for X,Y in product(F,repeat=2):
        ans,steps=prune_cosets([1,1],edges,[X,Y]);ref=explicit_prune([1,1],edges,[X,Y])
        assert (ans is None)==(ref is None)
        if ans is not None:
            assert all({x for x in product(range(3),repeat=1) if np.all(R@np.array(x)%3==t)}==s for (R,t),s in zip(ans,ref))
        count+=1
for _ in range(250):
    edges=[(c,d,rng.integers(0,3,(2,2)),rng.integers(0,3,2)) for c,d in [(0,1),(1,2),(2,0),(0,2)]]
    allowed=[(r,r@rng.integers(0,3,2)%3) for r in [S[i] for i in rng.integers(0,len(S),3)]]
    ans,steps=prune_cosets([2]*3,edges,allowed);ref=explicit_prune([2]*3,edges,allowed)
    assert (ans is None)==(ref is None)
    if ans is not None:
        assert all({x for x in product(range(3),repeat=2) if np.all(R@np.array(x)%3==t)}==s for (R,t),s in zip(ans,ref))
    count+=1
print('PASS exact affine allowed-set pruning cases',count,flush=True)
# Two opposite 96-coordinate seams, one erases the second coordinate.
# The greatest viable packet is a hyperplane with 3**95 values per context.
allowed=[(np.zeros((0,n),dtype=np.int64),np.zeros(0,dtype=np.int64))]*2
edges=[(0,1,T,np.zeros(n,dtype=np.int64)),(1,0,I,np.zeros(n,dtype=np.int64))]
ans,steps=prune_cosets([n,n],edges,allowed)
assert ans is not None and [len(r) for r,t in ans]==[1,1]
assert all(np.array_equal(r,I[1:2]) and np.all(t==0) for r,t in ans)
print('PASS implicit greatest packet, 96 coordinates, two hyperplanes,',steps,'strict rounds',flush=True)


# Seeded acquisition on a stable strongly connected affine packet.
def coordinates(B,V):
    m,n=B.shape
    C,p=rref(np.column_stack((B.T,V)),m+V.shape[1])
    assert p==list(range(m))
    return C[:,m:]

def normalize_root(dims,edges,C,root,seed):
    assert np.all(C[root][0]@seed%3==C[root][1])
    charts={root:(seed,null(C[root][0],dims[root]))}
    while len(charts)<len(dims):
        before=len(charts)
        for c,d,T,b in edges:
            if c in charts and d not in charts:
                x,B=charts[c];charts[d]=((T@x+b)%3,B@T.T%3)
        assert len(charts)>before
    m=len(charts[root][1]);G=[]
    for c,d,T,b in edges:
        x,B=charts[c];y,H=charts[d]
        assert len(rref(H,dims[d])[0])==m==len(rref(B,dims[c])[0])
        assert np.array_equal(rref(H,dims[d])[0],rref(null(C[d][0],dims[d]),dims[d])[0])
        assert np.all(C[d][0]@y%3==C[d][1])
        if m:
            solved=coordinates(H,np.column_stack((T@B.T%3,(T@x+b-y)%3)))
            A=solved[:,:m];s=solved[:,m]
            assert len(rref(A,m)[0])==m
        else:
            A=np.zeros((0,0),dtype=np.int64);s=np.zeros(0,dtype=np.int64)
            assert np.array_equal((T@x+b)%3,y)
        G.append((A,s))
    return charts,G

def orbit_hull(m,G):
    W=np.zeros((0,m),dtype=np.int64);history=[0]
    if not m:return W,history,True
    while True:
        rows=[W]+[v.reshape(1,m) for A,v in G]+[W@A.T%3 for A,v in G]
        Z=rref(np.concatenate(rows,axis=0),m)[0]
        if np.array_equal(Z,W):break
        assert len(Z)>len(W);W=Z;history.append(len(W))
    # Pure translations on the hull already span it: sufficient exactness.
    translations=[v for A,v in G if np.array_equal(W@A.T%3,W)]
    return W,history,len(rref(mat(translations,m),m)[0])==len(W)

def translation_word(W,G,target):
    m=len(target)
    if not len(W):
        assert not np.any(target)
        return []
    candidates=[i for i,(A,v) in enumerate(G) if np.array_equal(W@A.T%3,W)]
    offsets=mat([G[i][1] for i in candidates],m)
    _,p=rref(offsets.T,len(candidates))
    assert len(p)==len(W)
    basis=offsets[p]
    coeff=coordinates(basis,np.asarray(target).reshape(m,1))[:,0]
    word=[candidates[j] for j,k in zip(p,coeff) for _ in range(int(k))]
    x=np.zeros(m,dtype=np.int64)
    for j in word:x=(G[j][0]@x+G[j][1])%3
    assert np.array_equal(x,target)
    return word

def graph_orbit(dims,edges,root,seed):
    S=[set() for n in dims];S[root].add(tuple(seed));todo=[(root,tuple(seed))]
    for c,x in todo:
        for a,b,T,v in edges:
            if a!=c:continue
            y=tuple((T@np.array(x,dtype=np.int64)+v)%3)
            if y not in S[b]:S[b].add(y);todo.append((b,y))
    return S

def check_seed(dims,edges,C,seed):
    charts,G=normalize_root(dims,edges,C,0,seed);m=len(charts[0][1]);W,h,exact=orbit_hull(m,G)
    orbit=graph_orbit(dims,edges,0,seed);strict=False
    if exact:
        for v in span(W,m):translation_word(W,G,np.array(v,dtype=np.int64))
    for c,(x,B) in charts.items():
        points={tuple((x+np.array(v,dtype=np.int64)@B)%3) for v in span(W,m)}
        diffs=mat([np.array(y)-x for y in orbit[c]],dims[c])
        assert np.array_equal(rref(W@B%3,dims[c])[0],rref(diffs,dims[c])[0])
        assert orbit[c]<=points
        if exact:assert orbit[c]==points
        strict |= orbit[c]!=points
    return exact,strict

small=certified=gap=0
for a,b,c,d in product(range(3),repeat=4):
    es=[(0,1,np.array([[a]]),np.array([b])),(1,0,np.array([[c]]),np.array([d]))]
    C,_=prune_cosets([1,1],es,[F[0],F[0]])
    if C is None:continue
    for s in range(3):
        seed=np.array([s])
        if not np.all(C[0][0]@seed%3==C[0][1]):continue
        ex,st=check_seed([1,1],es,C,seed);small+=1;certified+=ex;gap+=st
for trial in range(300):
    es=[]
    for c,d in [(0,1),(1,2),(2,0),(0,2)]:
        A=rng.integers(0,3,(2,2));b=rng.integers(0,3,2)
        if trial%2==0:
            while len(rref(A,2)[0])!=2:A=rng.integers(0,3,(2,2))
        es.append((c,d,A,b))
    C,_=prune_cosets([2]*3,es,[(np.zeros((0,2),dtype=np.int64),np.zeros(0,dtype=np.int64))]*3)
    if C is None:continue
    for s in product(range(3),repeat=2):
        seed=np.array(s)
        if not np.all(C[0][0]@seed%3==C[0][1]):continue
        ex,st=check_seed([2]*3,es,C,seed);small+=1;certified+=ex;gap+=st
print('PASS seeded affine charts',small,'translation-certified',certified,'strict hull overapproximations',gap,flush=True)
n=96;I=np.eye(n,dtype=np.int64);seed=np.zeros(n,dtype=np.int64)
C=[(np.zeros((0,n),dtype=np.int64),np.zeros(0,dtype=np.int64))]*2
es=[(0,1,I,seed),(1,0,I,seed)]+[(1,0,I,I[i]) for i in range(48)]
charts,G=normalize_root([n,n],es,C,0,seed);W,h,ex=orbit_hull(n,G)
assert ex and len(W)==48 and np.array_equal(W,I[:48])
target=2*I[:48].sum(axis=0)%3
word=translation_word(W,G,target);assert len(word)==96
print('PASS exact 96-trit least packet,',3**48,'points per context, rank history',h,'; target reopened in',len(word),'generator moves',flush=True)
es=[(0,0,np.array([[2]]),np.array([0]))];C=[F[0]]
ex,st=check_seed([1],es,C,np.array([1]));assert not ex and st
from itertools import combinations, permutations
pairs=list(combinations(range(4),2));idx={p:i for i,p in enumerate(pairs)}
def permute_edges(x,p):
    y=[0]*len(pairs)
    for i,(a,b) in enumerate(pairs):y[idx[tuple(sorted((p[a],p[b])))]]=x[i]
    return tuple(y)
perms=list(permutations(range(4)));swaps=[]
for i in range(3):
    p=list(range(4));p[i],p[i+1]=p[i+1],p[i];swaps.append(p)
for x in product(range(2),repeat=6):
    seen={x};queue=[x]
    for y in queue:
        for p in swaps:
            z=permute_edges(y,p)
            if z not in seen:seen.add(z);queue.append(z)
    assert seen=={permute_edges(x,p) for p in perms}
print('PASS graph relabelling orbit, all 64 graphs on four labelled vertices',flush=True)


# TOE H12/H15 specialization: one witnessed row at a time, then reopen
# only certificates that read the changed endpoint. Reuse the matrix core.
from collections import deque

def guided_acquire(dims, edges, obs, previous=None, changed=None):
    # If changed is supplied, all unchecked edge certificates must already
    # hold on the starting rows. Insertion into a stable family has this
    # property. Deletion is handled separately, not by monotone refinement.
    R=[rref(A,n)[0] for A,n in zip(obs if previous is None else previous,dims)]
    added=set()
    if previous is not None:
        new=[rref(stack(a,b),n)[0] for a,b,n in zip(R,obs,dims)]
        added={c for c,(a,b) in enumerate(zip(R,new)) if not np.array_equal(a,b)}
        R=new
    incident=[[] for _ in dims]
    for i,(c,d,A,b) in enumerate(edges):
        incident[c].append(i)
        if c!=d:incident[d].append(i)
    initial=set(range(len(edges))) if changed is None else set(changed)
    for c in added:initial.update(incident[c])
    queue=deque(sorted(initial))
    pending=set(queue); witnesses=[]; checks=0
    def refine(c, rows, edge, direction):
        for row in rows:
            K=null(R[c],dims[c]); values=K@row%3
            hits=np.flatnonzero(values)
            if not len(hits):continue
            v=K[hits[0]].copy(); old=R[c]
            # Actual old fibre pair (0,v), distinguished by the new row.
            assert not np.any(old@v%3) and row@v%3!=0
            R[c]=rref(stack(old,row.reshape(1,-1)),dims[c])[0]
            assert len(R[c])==len(old)+1
            witnesses.append((edge,direction,c,v.copy(),row.copy()))
            for j in incident[c]:
                if j not in pending:queue.append(j);pending.add(j)
    while queue:
        i=queue.popleft();pending.remove(i);checks+=1
        c,d,A,b=edges[i]
        refine(c,R[d]@A%3,i,'forward')
        image=null(R[c],dims[c])@A.T%3
        H=null(image,dims[d]);assert not np.any(image@H.T%3)
        refine(d,H,i,'backward')
    return R,witnesses,checks

# Addition of a relation is a monotone refinement. Deletion is NOT:
# restart its old weak component from original consumer rows; other
# components have no incidence dependency and keep their certificates.
def remove_edge(dims,edges,obs,previous,index):
    c,d,_,_=edges[index];affected={c,d}
    while True:
        old=set(affected)
        for a,b,_,_ in edges:
            if a in affected or b in affected:affected.update((a,b))
        if old==affected:break
    new=edges[:index]+edges[index+1:]
    start=[obs[c] if c in affected else previous[c] for c in range(len(dims))]
    work=[i for i,(a,b,_,_) in enumerate(new) if a in affected or b in affected]
    R,w,checks=guided_acquire(dims,new,obs,start,work)
    return R,affected,checks

def eq_rows(A,B):return all(np.array_equal(a,b) for a,b in zip(A,B))

def test_toe_guided():
    rng=np.random.default_rng(20261214); total=0; rows=0; checks=0
    for _ in range(300):
        dims=[2]*4
        edges=[(a,b,rng.integers(0,3,(2,2)),rng.integers(0,3,2)) for a,b in [(0,1),(1,0),(2,3),(3,2)]]
        obs=[rng.integers(0,3,(int(rng.integers(0,3)),2)) for _ in dims]
        old,w,k=guided_acquire(dims,edges,obs);ref,_=acquire(dims,edges,obs)
        assert eq_rows(old,ref);rows+=len(w);checks+=k;total+=1
        # Insert an actual edge, possibly joining independent components.
        a,b=map(int,rng.integers(0,4,2));new=edges+[(a,b,rng.integers(0,3,(2,2)),rng.integers(0,3,2))]
        got,w,k=guided_acquire(dims,new,obs,old,[len(edges)])
        ref,_=acquire(dims,new,obs);assert eq_rows(got,ref);rows+=len(w);checks+=k;total+=1
        j=int(rng.integers(0,len(new)));got,affected,k=remove_edge(dims,new,obs,got,j)
        ref,_=acquire(dims,new[:j]+new[j+1:],obs);assert eq_rows(got,ref);checks+=k;total+=1
    # Large unrelated inventory: only the selected component is reopened.
    n=8;count=64;I=np.eye(n,dtype=np.int64);T=I.copy();T[1,1]=0;z=np.zeros(n,dtype=np.int64)
    dims=[n]*(2*count);obs=[I[:1]]*len(dims)
    es=[(a,b,I,z) for i in range(count) for a,b in [(2*i,2*i+1),(2*i+1,2*i)]]
    old,_,_=guided_acquire(dims,es,obs)
    new=es+[(0,1,T,z)];got,w,k=guided_acquire(dims,new,obs,old,[len(es)])
    ref,h=acquire(dims,new,obs);assert eq_rows(got,ref)
    assert [len(r) for r in got[:2]]==[2,2] and all(len(r)==1 for r in got[2:])
    assert {v[2] for v in w}=={0,1} and len(w)==2
    restored,affected,removed=remove_edge(dims,new,obs,got,len(es))
    assert affected=={0,1} and eq_rows(restored,old)
    assert k<len(new) and removed==2
    print('PASS TOE guided',total,'batch-equivalence cases;',rows,'strict row witnesses;',checks,'edge checks')
    print('PASS local change',len(dims),'contexts;',len(new),'edges;',k,'incremental vs',len(new)*len(h),'batch edge checks;',removed,'after deletion')

test_toe_guided()
