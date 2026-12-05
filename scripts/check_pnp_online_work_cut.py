#!/usr/bin/env python3
"""Scoped exact online work-cut splice control for the Lean terminal Machine."""
from random import Random
from itertools import combinations
from collections import defaultdict

def trace(M,N,x,T):
    # States 0..q-1; accept -1/reject -2; work blank 2.
    # Signed work head; input cursor can stay or consume.
    q=h=p=0; tape={}; C=[(q,h,p,dict(tape))]
    for _ in range(T):
        if q>=0:
            a=(x>>p)&1 if p<N else 2
            q,w,d,take=M[q,tape.get(h,2),a]
            tape[h]=w;h+=d;p+=int(take and p<N)
        C.append((q,h,p,dict(tape)))
    return C

def signature(C,b):
    return tuple((t,1 if v[1]>b else -1,v[0],v[2]) for t,(u,v) in enumerate(zip(C,C[1:]),1) if (u[1]<=b)!=(v[1]<=b))

def splice(M,N,x,y,T,b,X,Y):
    assert signature(X,b)==signature(Y,b)
    owned={};cross_overlap=set();side_owner={}
    for t,(a,c) in enumerate(zip(X,Y)):
        assert (a[1]<=b)==(c[1]<=b)
        if t==T or a[0]<0 and c[0]<0:continue
        left=a[1]<=b; donor=a if left else c; src=x if left else y
        if donor[0]<0:continue
        p=donor[2]
        if p>=N:continue
        v=(src>>p)&1
        if p in owned and owned[p]!=v:return None
        if p in side_owner and side_owner[p]!=left:cross_overlap.add(p)
        side_owner[p]=left;owned[p]=v
    Z=sum(v<<p for p,v in owned.items());C=trace(M,N,Z,T)
    for a,c,h in zip(X,Y,C):
        donor=a if a[1]<=b else c
        assert h[:3]==donor[:3]
        for i in set(a[3])|set(c[3])|set(h[3]):
            assert h[3].get(i,2)==(a if i<=b else c)[3].get(i,2)
    assert cross_overlap<=set(z[3] for z in signature(X,b))
    return Z,len(cross_overlap)

def main():
    rng=Random(7911); checks=conflicts=overlaps=nontriv=groups=0
    N,T=4,16
    for trial in range(250):
        M={(q,w,a):(rng.choice([-1,-2,0,1,2,3]),rng.randrange(3),rng.randrange(-1,2),bool(rng.randrange(2))) for q in range(4) for w in range(3) for a in range(3)}
        C={x:trace(M,N,x,T) for x in range(1<<N)}
        for b in range(-3,4):
            D=defaultdict(list)
            for x,X in C.items():
                if X[-1][0]!=-1:continue
                t=next(t for t,c in enumerate(X) if c[0]<0)
                D[signature(X,b),t].append(x)
            for (sig,t),xs in D.items():
                if len(xs)>1:groups+=1
                for x,y in combinations(xs,2):
                    z=splice(M,N,x,y,T,b,C[x],C[y])
                    if z is None:conflicts+=1;continue
                    Z,k=z;checks+=1;overlaps+=bool(k);nontriv+=Z not in (x,y)
                    assert trace(M,N,Z,T)[-1][0]==-1
    print('same-label groups',groups,'consistent splices',checks,'refused inconsistent input ownership',conflicts,'shared boundary input',overlaps,'nontrivial hybrid',nontriv,flush=True)
    # A stay on the input cursor across the work cut creates an
    # indispensable overlap check. Both parents accept.
    M={(q,w,a):((-1 if q==1 else 1),w,1 if q==0 else 0,False) for q in range(2) for w in range(3) for a in range(3)}
    X,Y=trace(M,4,0,2),trace(M,4,1,2)
    assert signature(X,0)==signature(Y,0) and splice(M,4,0,1,2,0,X,Y) is None
    # Actual standard AND/OR/NOT cap1 on two inputs, no free constants.
    # Enumerate every legal output of zero or one gate.
    def table(a,b,op):
        return sum(((op>>(2*((x>>a)&1)+((x>>b)&1)))&1)<<x for x in range(4))
    L={10,12}|{table(a,b,op) for a in range(2) for b in range(2) for op in (8,14,3) if op!=3 or a==b}
    assert L=={3,5,8,10,12,14}
    M={(q,w,a):((-1 if q==3 else q+1),w,1 if q==1 else 0,True) for q in range(4) for w in range(3) for a in range(3)}
    X,Y=trace(M,4,8,4),trace(M,4,5,4)
    z,k=splice(M,4,8,5,4,0,X,Y)
    assert 8 in L and 5 in L and z not in L and z==4
    assert trace(M,4,z,4)[-1][0]==-1
    print('explicit overlap refusal and cap1 low-low-high false positive PASS',flush=True)


# Exact standardGate codes in the original MCSP terminal owner.
def legal_circuit(n,C):
    gs,out=C
    return 0<=out<n+len(gs) and all(0<=a<n+i and 0<=b<n+i and op in (8,14,3) and (op!=3 or a==b) for i,(a,b,op) in enumerate(gs))

def circuit_table(n,C):
    assert legal_circuit(n,C);gs,out=C;word=0
    for x in range(1<<n):
        v=[(x>>j)&1 for j in range(n)]
        for a,b,op in gs:v.append((op>>(2*v[a]+v[b]))&1)
        word|=v[out]<<x
    return word

def mux_splice(n,X,Y,cursors,start_right):
    """Actual legal AND/OR/NOT circuit for the donor-filled online splice."""
    assert n>=1 and legal_circuit(n,X) and legal_circuit(n,Y)
    q=len(cursors);N=1<<n;assert list(cursors)==sorted(cursors) and all(0<=k<=N for k in cursors)
    switches=[]
    for k in cursors:
        if k==0:start_right=not start_right
        elif k==N:continue
        elif switches and switches[-1]==k:switches.pop()
        else:switches.append(k)
    if not switches:return Y if start_right else X
    G=list(X[0]);a=X[1];off=len(G)
    def remap(i):return i if i<n else i+off
    G.extend((remap(u),remap(v),op) for u,v,op in Y[0]);b=remap(Y[1])
    def gate(u,v,op):
        G.append((u,v,op));return n+len(G)-1
    def neg(u):return gate(u,u,3)
    def xor(u,v):return gate(gate(u,v,14),neg(gate(u,v,8)),8)
    def ge(k):
        i=(k&-k).bit_length()-1;v=i
        for j in range(i+1,n):v=gate(j,v,8 if k>>j&1 else 14)
        return v
    m=ge(switches[0])
    for k in switches[1:]:m=xor(m,ge(k))
    if start_right:m=neg(m)
    out=gate(gate(neg(m),a,8),gate(m,b,8),14)
    C=G,out
    assert legal_circuit(n,C) and len(G)<=len(X[0])+len(Y[0])+q*(n+3)+1
    return C

def donor_table(n,x,y,cursors,start_right):
    return sum((((y if (start_right^bool(sum(k<=i for k in cursors)%2)) else x)>>i)&1)<<i for i in range(1<<n))

def augmented_signature(C,b,N,x):
    return tuple(row+((x>>row[3])&1 if row[3]<N else 2,) for row in signature(C,b))

def circuit_splice_controls():
    rng=Random(8101);checks=bits=0
    def random_circuit(n):
        G=[]
        for i in range(rng.randrange(8)):
            a=rng.randrange(n+i);op=rng.choice((8,14,3));b=a if op==3 else rng.randrange(n+i);G.append((a,b,op))
        return G,rng.randrange(n+len(G))
    for n in range(1,7):
        for _ in range(120):
            X,Y=random_circuit(n),random_circuit(n);x,y=circuit_table(n,X),circuit_table(n,Y);c=sorted(rng.randrange((1<<n)+1) for _ in range(rng.randrange(13)));r=bool(rng.randrange(2));Z=mux_splice(n,X,Y,c,r)
            assert circuit_table(n,Z)==donor_table(n,x,y,c,r);checks+=1;bits+=1<<n
    print('legal splice circuits',checks,'address checks',bits,flush=True)
    N,T=4,16;n=2;L={}
    for a in range(n):
        L[circuit_table(n,([],a))]=([],a)
        for b in range(n):
            for op in (8,14,3):
                C=([(a,b,op)],n)
                if legal_circuit(n,C):L.setdefault(circuit_table(n,C),C)
    assert set(L)=={3,5,8,10,12,14}
    runs=high=shared=0
    for _ in range(250):
        M={(q,w,a):(rng.choice([-1,-2,0,1,2,3]),rng.randrange(3),rng.randrange(-1,2),bool(rng.randrange(2))) for q in range(4) for w in range(3) for a in range(3)}
        Xs={x:trace(M,N,x,T) for x in L}
        for b in range(-3,4):
            D=defaultdict(list)
            for x,X in Xs.items():
                if X[-1][0]!=-1:continue
                t=next(t for t,c in enumerate(X) if c[0]<0)
                D[t,augmented_signature(X,b,N,x)].append(x)
            for (t,sig),xs in D.items():
                for x,y in combinations(xs,2):
                    cursors=[row[3] for row in sig];z=circuit_table(n,mux_splice(n,L[x],L[y],cursors,b<0));C=trace(M,N,z,T)
                    for a,c,h in zip(Xs[x],Xs[y],C):
                        donor=a if a[1]<=b else c
                        assert h[:3]==donor[:3]
                        for i in set(a[3])|set(c[3])|set(h[3]):assert h[3].get(i,2)==(a if i<=b else c)[3].get(i,2)
                    assert C[-1][0]==-1;runs+=1;high+=z not in L;shared+=bool(cursors)
                    if z not in L:print('high control',x,y,z,b,sig,flush=True)
    print('actual same augmented label splices',runs,'high at original cap1',high,'with crossings',shared,flush=True)
    assert (checks,bits,runs,high,shared)==(720,15120,3474,1,273)

if __name__=='__main__':
    main()
    circuit_splice_controls()
