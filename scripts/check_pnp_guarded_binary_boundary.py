"""Bounded guarded local relations; exact binary-clause consumer and reopening."""
from itertools import combinations
from check_pnp_affine_normal_components import bits, satisfies, Budget, Exhausted

def binary_relation(d, allowed, B):
    """All missing unary/pair orientations; admit only exact relation."""
    C=[]
    for I in [(i,) for i in range(d)]+list(combinations(range(d),2)):
        seen=set()
        for x in allowed:
            B.pay('guard_relation_probe');seen.add(sum(((x>>i)&1)<<j for j,i in enumerate(I)))
        for v in range(1<<len(I)):
            if v not in seen:C.append(tuple((i,1^((v>>j)&1)) for j,i in enumerate(I)))
    if not allowed:return [()]
    S=set(allowed)
    for x in range(1<<d):
        B.pay('guard_relation_exact',1+len(C))
        if (x in S)!=all(any((x>>i&1)==b for i,b in c) for c in C):return None
    return C

def implication_point(n,C,B):
    """Section76 implication criterion, SCC witness rather than prefix rescans."""
    B.pay('guard_scc_init',1+2*n);A=[[] for _ in range(2*n)];R=[[] for _ in A]
    for c in C:
        if not c:return None
        a=2*c[0][0]+c[0][1];b=2*c[-1][0]+c[-1][1]
        for u,v in ((a^1,b),(b^1,a)):
            B.pay('guard_scc_edge');A[u].append(v);R[v].append(u)
    seen=set();order=[]
    for u in range(2*n):
        if u in seen:continue
        seen.add(u);Q=[(u,iter(A[u]))]
        while Q:
            v,it=Q[-1];w=next(it,None);B.pay('guard_scc_walk')
            if w is None:Q.pop();order.append(v)
            elif w not in seen:seen.add(w);Q.append((w,iter(A[w])))
    comp=[-1]*(2*n);k=0
    for u in reversed(order):
        if comp[u]>=0:continue
        comp[u]=k;Q=[u]
        while Q:
            v=Q.pop();B.pay('guard_scc_walk')
            for w in R[v]:
                B.pay('guard_scc_walk')
                if comp[w]<0:comp[w]=k;Q.append(w)
        k+=1
    if any(comp[2*i]==comp[2*i+1] for i in range(n)):return None
    x=sum(int(comp[2*i+1]>comp[2*i])<<i for i in range(n))
    assert all(any((x>>i&1)==b for i,b in c) for c in C)
    return x

def guarded_boundary_point(n,F,B,local_cap=10,port_cap=6):
    """Wide scopes discover blocks; binary cross scopes form the original consumer."""
    B.pay('guard_init',n+1);parent=list(range(n))
    def root(i):
        while parent[i]!=i:
            B.pay('guard_find');parent[i]=parent[parent[i]];i=parent[i]
        return i
    scopes=[]
    for A in F:
        m=0
        for a,b in A:m|=a;B.pay('guard_scope')
        I=tuple(bits(m));B.pay('guard_scope',len(I));scopes.append(I)
        if not I:return None
        if len(I)>2:
            for i in I[1:]:parent[root(i)]=root(I[0])
    groups={}
    for i in range(n):groups.setdefault(root(i),[]).append(i)
    if len(groups)<2 or max(map(len,groups.values()),default=0)>local_cap:return None
    owned={i:k for k,I in groups.items() for i in I};local={k:[] for k in groups};ports={k:set() for k in groups};C=[]
    for A,I in zip(F,scopes):
        B.pay('guard_assign',1+len(I));K={owned[i] for i in I}
        if len(K)==1:local[next(iter(K))].append(A);continue
        assert len(I)<=2
        for i in I:ports[owned[i]].add(i)
        for t in range(1<<len(I)):
            x=sum(((t>>j)&1)<<i for j,i in enumerate(I));B.pay('guard_cross',1+len(A))
            if not satisfies(x,(),(A,)):C.append(tuple((i,1^((t>>j)&1)) for j,i in enumerate(I)))
    if max(map(len,ports.values()),default=0)>port_cap:return None
    receipts=[];bank={};relations=[]
    for key,I in groups.items():
        d=len(I);J={i:j for j,i in enumerate(I)};P=sorted(ports[key]);p=[J[i] for i in P]
        A0=[]
        for A in local[key]:
            B.pay('guard_local_transport',1+len(A))
            A0.append(tuple((sum(1<<J[i] for i in bits(a)),b) for a,b in A))
        sig=(d,tuple(p),tuple(sorted(set(A0))))
        if sig in bank:
            B.pay('guard_cache_hit',1+len(A0));E,table=bank[sig]
        else:
            m=1<<d;words=(m+63)//64;full=(1<<m)-1;live=full;cache={}
            B.pay('guard_characters',words*(d+1))
            basis=[(full//((1<<(1<<j))+1))<<(1<<j) for j in range(d)]
            def parity(a):
                if a not in cache:
                    B.pay('guard_character',words*(1+a.bit_count()));v=0
                    for j in bits(a):v^=basis[j]
                    cache[a]=v
                return cache[a]
            for A in sig[2]:
                z=full
                for a,b in A:
                    B.pay('guard_local_row',words+1)
                    v=parity(a);z&=v if b else full^v
                live&=full^z;B.pay('guard_local_flat',words)
            table={}
            for x in bits(live):
                B.pay('guard_table',1+len(p));v=sum(((x>>i)&1)<<j for j,i in enumerate(p))
                table.setdefault(v,x)
            E=binary_relation(len(p),table,B)
            bank[sig]=E,table
        if not table:return None
        relations.append((P,table,E));receipts.append((I,P,table))
    # Reindex only acquired ports for the actual implication consumer.
    P=sorted({i for I,Q,t in receipts for i in Q});index={i:j for j,i in enumerate(P)}
    from check_pnp_guarded_relation_consumer import consumer_point
    y=consumer_point(len(P),[tuple((index[i],b) for i,b in c) for c in C],[(tuple(index[i] for i in Q),T,E) for Q,T,E in relations],B)
    if y is None:return None
    x=0
    for I,Q,T in receipts:
        B.pay('guard_reopen',1+len(I)+len(Q));v=sum(((y>>index[i])&1)<<j for j,i in enumerate(Q));z=T[v]
        x|=sum(((z>>j)&1)<<i for j,i in enumerate(I))
    if not satisfies(x,(),F):return None
    B.pay('guard_admission')
    return x
