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

if __name__=='__main__':main()
