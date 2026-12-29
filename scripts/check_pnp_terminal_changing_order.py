"""Changing-order binary address controls, original standard gate basis."""
from random import Random
from itertools import combinations
from collections import Counter

def permutation(k,c):
    P=list(range(k))
    for j in range(k-1):
        if c>>j&1:P[j],P[j+1]=P[j+1],P[j]
    return tuple(P)

def address(k,i):
    return sum(((i>>j)&1)<<r for r,j in enumerate(permutation(k,i>>k)))

def eval_circuit(n,G,out,i):
    v=[(i>>j)&1 for j in range(n)]
    for a,b,op in G:v.append((op>>(2*v[a]+v[b]))&1)
    return v[out]

def compile_address(n,k):
    assert 2<=k and 2*k-1<=n
    G=[];V=list(range(k))
    def gate(a,b,op):
        G.append((a,b,op));return n+len(G)-1
    for j in range(k-1):
        c=k+j;a,b=V[j:j+2];d=gate(c,c,3)
        V[j]=gate(gate(d,a,8),gate(c,b,8),14)
        V[j+1]=gate(gate(d,b,8),gate(c,a,8),14)
    assert len(G)==7*(k-1)
    assert all(a<n+i and b<n+i and op in (3,8,14) and (op!=3 or a==b) for i,(a,b,op) in enumerate(G))
    return G,V

def table(k,u,n):return tuple((u>>address(k,i))&1 for i in range(1<<n))

def hybrid(k,u,v,mask,n):return tuple(((v if mask>>i&1 else u)>>address(k,i))&1 for i in range(1<<n))

def known_chart_check(w,k):
    """Scoped one-head cell-access test, host counters NOT actual TM clock."""
    tape=list(w);N=len(tape);a=1<<k;head=0;movement=0
    # Copy first block to a second track; propagate exact same block rightwards.
    P=[None]*N
    def move(i):
        nonlocal head,movement
        movement+=abs(i-head);head=i
    for i in range(a):move(i);P[i]=tape[i]
    for base in range(0,N,a):
        if base:
            for j in range(a):
                move(base-a+j);v=P[head];move(base+j);P[head]=v
        for j in range(a):
            i=base+j;move(i);b=tape[head];move(base+address(k,i));v=P[head]
            if b!=v:return False,movement
    return True,movement

def main():
    rng=Random(3202);perms=bits=profiles=pairs=0
    for k in range(2,8):
        n=2*k-1;G,V=compile_address(n,k)
        S={permutation(k,c) for c in range(1<<(k-1))};assert len(S)==1<<(k-1);perms+=len(S)
        for i in range(1<<n):
            assert sum(eval_circuit(n,G,v,i)<<j for j,v in enumerate(V))==address(k,i);bits+=1
    assert permutation(3,3)==(1,2,0) # order of adjacent transpositions matters
    # Exhaustive projection fibres for tiny changing-order charts.
    for k in (2,3):
        n=2*k-1;N=1<<n;a=1<<k
        for _ in range(30):
            mask=rng.getrandbits(N);L={address(k,i) for i in range(N) if not mask>>i&1};R={address(k,i) for i in range(N) if mask>>i&1}
            # Project all pairs to only the retained coordinates; an actual hybrid
            # is determined by these bits, checked directly on sampled pairs.
            l=sum(1<<j for j in L);r=sum(1<<j for j in R)
            C=Counter((u&l,v&r) for u in range(1<<a) for v in range(1<<a));assert len(C)==1<<(len(L)+len(R)) and set(C.values())=={1<<(2*a-len(L)-len(R))}
            pairs+=sum(C.values());profiles+=1
            for j in range(20):
                u,v=rng.randrange(1<<a),rng.randrange(1<<a)
                assert hybrid(k,u,v,mask,n)==hybrid(k,u&l,v&r,mask,n)
    print('permutations',perms,'address checks',bits,'profiles',profiles,'ordered pairs',pairs,flush=True)
    checks=bad=0;rows=[]
    for k in range(2,7):
        n=2*k-1;N=1<<n;a=1<<k;peak=0
        for _ in range(20):
            u=rng.getrandbits(a);v=u^(1<<rng.randrange(a));x=table(k,u,n);y=table(k,v,n)
            # First block remains u. Switch to v on a full later block.
            m=((1<<a)-1)<<a;z=hybrid(k,u,v,m,n)
            for w,expected in ((x,True),(y,True),(z,False)):
                ok,steps=known_chart_check(w,k);assert ok==expected;checks+=1;bad+=not ok;peak=max(peak,steps)
        rows.append((k,N,a,peak))
    print('known chart',checks,'rejected',bad,'movement',rows,flush=True)
if __name__=='__main__':main()
