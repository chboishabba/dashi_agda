"""Exact joint boundary consumers: no closure assumption across mixed relations."""
from itertools import combinations
from check_pnp_affine_normal_components import canon,chart,bits
from check_pnp_guarded_binary_boundary import implication_point,binary_relation

def affine_rows(d,S,B):
    if not S:return None
    u=min(S);B.pay('guard_affine_span',1+len(S)*(d+1)**2)
    R=canon((x^u,0) for x in S)
    if len(S)!=1<<len(R):return None
    return tuple((a,(a&u).bit_count()%2) for a in chart(d,R)[1])

def prime_cnf(d,S,B):
    """Greedy minimal excluded subcube for each uncovered rejected word."""
    C=[];full=(1<<d)-1
    for x in range(1<<d):
        B.pay('guard_prime_point')
        if x in S:continue
        B.pay('guard_prime_cover',1+len(C)*d)
        if any(all((x>>i&1)!=b for i,b in c) for c in C):continue
        m=full
        for i in range(d):
            q=m^(1<<i);B.pay('guard_prime_test',1+len(S))
            if all((x^y)&q for y in S):m=q
        C.append(tuple((i,1^(x>>i&1)) for i in bits(m)))
    return C

def horn_point(n,C,B):
    """Section103 shared renaming constraints; exact Horn least fixed point."""
    G=[]
    for c in C:
        for a,b in combinations(c,2):B.pay('guard_gauge_pair');G.append((a,b))
    g=implication_point(n,G,B)
    if g is None:return None
    B.pay('guard_horn_init',1+n+len(C));uses=[[] for _ in range(n)];pending=[];heads=[];ready=[]
    for j,c in enumerate(C):
        H=[(i,b^(g>>i&1)) for i,b in c];B.pay('guard_horn_clause',1+len(H))
        pos=[i for i,b in H if b];neg=[i for i,b in H if not b]
        if len(pos)>1:return None
        heads.append(pos[0] if pos else None);pending.append(len(neg))
        if not neg:ready.append(j)
        for i in neg:uses[i].append(j)
    x=0
    while ready:
        j=ready.pop();B.pay('guard_horn_fire');i=heads[j]
        if i is None:return None
        if x>>i&1:continue
        x|=1<<i
        for j in uses[i]:
            B.pay('guard_horn_update');pending[j]-=1
            if not pending[j]:ready.append(j)
    return x^g

def affine_pivots(R,B):
    piv={}
    for a,b in R:
        B.pay('guard_affine_row',1+max(1,a.bit_length()))
        while a:
            j=a.bit_length()-1;B.pay('guard_affine_pivot')
            if j not in piv:piv[j]=(a,b);break
            u,v=piv[j];B.pay('guard_affine_xor',1+j);a^=u;b^=v
        else:
            if b:return None
    return piv

def affine_point(n,R,B):
    """Section76 pivot reduction with actual sparse elimination charges."""
    piv=affine_pivots(R,B)
    if piv is None:return None
    B.pay('guard_affine_sort',1+len(piv)*max(1,n.bit_length()))
    x=0
    for j,(a,b) in sorted(piv.items()):
        B.pay('guard_affine_backsolve',2+j)
        if (a&x).bit_count()%2!=b:x|=1<<j
    return x

def hull_rows(d,S,B):
    if not S:return None
    u=min(S);B.pay('guard_hull_span',1+len(S)*(d+1)**2)
    R=canon((x^u,0) for x in S)
    return tuple((a,(a&u).bit_count()%2) for a in chart(d,R)[1])

def affine_rechart(n,C,relations,B,port_cap=6):
    """Exact joint affine hull, then actual induced local relations."""
    scopes={}
    for c in C:
        P=tuple(sorted({i for i,b in c}));scopes.setdefault(P,[]).append(c)
        B.pay('guard_hull_bridge',1+len(c))
    tables=[(tuple(P),S) for P,S,E in relations]
    for P,D in scopes.items():
        if len(P)>port_cap:return None
        J={i:j for j,i in enumerate(P)}
        B.pay('guard_hull_table',(1<<len(P))*(1+sum(len(c)+1 for c in D)))
        S={x for x in range(1<<len(P)) if all(any(x>>J[i]&1==b for i,b in c) for c in D)}
        tables.append((P,S))
    bank={};rows=[]
    for P,S in tables:
        if not S:return None
        key=(len(P),tuple(sorted(S)));B.pay('guard_hull_key',1+len(S))
        if key not in bank:bank[key]=hull_rows(len(P),S,B)
        for a,b in bank[key]:
            B.pay('guard_hull_row',1+a.bit_count())
            rows.append((sum(1<<P[i] for i in bits(a)),b))
    if not rows:return None
    piv=affine_pivots(rows,B)
    if piv is None or not piv:return None
    free=[i for i in range(n) if i not in piv];J={i:j for j,i in enumerate(free)}
    # Highest-pivot triangular rows give each dependent coordinate from
    # already constructed lower coordinates. No dense RREF acquisition.
    forms=[];u=0
    for i in range(n):
        B.pay('guard_hull_form')
        if i not in piv:forms.append(1<<J[i]);continue
        a,b=piv[i];a^=1<<i;v=0
        for j in bits(a):
            B.pay('guard_hull_form',1+max(v.bit_length(),forms[j].bit_length()))
            v^=forms[j];b^=(u>>j)&1
        forms.append(v);u|=b<<i
    out=[]
    for P,S in tables:
        mask=0
        for i in P:mask|=forms[i]
        Q=tuple(bits(mask));B.pay('guard_hull_support',1+len(P)+len(Q))
        if len(Q)>port_cap:return None
        JQ={i:j for j,i in enumerate(Q)}
        A=[sum(1<<JQ[j] for j in bits(forms[i])) for i in P]
        z=sum(((u>>i)&1)<<j for j,i in enumerate(P));H=set()
        for x in range(1<<len(Q)):
            B.pay('guard_hull_induced',1+len(P))
            w=z^sum(((a&x).bit_count()%2)<<j for j,a in enumerate(A))
            if w in S:H.add(x)
        if not H:return None
        if len(H)==1<<len(Q):continue
        out.append((Q,H,binary_relation(len(Q),H,B)))
    return len(free),u,tuple(forms),out

def rechart_lift(u,forms,y,B):
    B.pay('guard_hull_reopen',1+sum(1+a.bit_length() for a in forms))
    return u^sum(((a&y).bit_count()%2)<<i for i,a in enumerate(forms))

def consumer_point(n,C,relations,B,rechart=True):
    """C is bridge clauses; relations are (ordered global ports, exact table, binary CNF or None)."""
    if any(not S for P,S,E in relations):return None
    if all(E is not None for P,S,E in relations):
        clauses=C+[tuple((P[i],b) for i,b in c) for P,S,E in relations for c in E]
        return implication_point(n,clauses,B)
    def valid(x):
        for c in C:
            B.pay('guard_consumer_verify',1+len(c))
            if not any(x>>i&1==b for i,b in c):return False
        for P,S,E in relations:
            B.pay('guard_consumer_verify',1+len(P))
            if sum(((x>>i)&1)<<j for j,i in enumerate(P)) not in S:return False
        return True
    for x in (0,(1<<n)-1):
        if valid(x):B.pay('guard_constant_exit');return x
    # A single common affine language, including the bridge relations.
    R=[];ok=True;bank={}
    bridges={}
    for c in C:
        P=tuple(sorted({i for i,b in c}));bridges.setdefault(P,[]).append(c);B.pay('guard_bridge_group',1+len(c))
    for P,D in bridges.items():
        J={i:j for j,i in enumerate(P)};B.pay('guard_bridge_table',(1<<len(P))*(1+len(D)))
        S={x for x in range(1<<len(P)) if all(any(x>>J[i]&1==b for i,b in c) for c in D)}
        key=(len(P),tuple(sorted(S)));B.pay('guard_affine_bridge')
        if key not in bank:bank[key]=affine_rows(len(P),S,B)
        A=bank[key]
        if A is None:ok=False;break
        R.extend((sum(1<<P[i] for i in bits(a)),b) for a,b in A)
    if ok:
        for P,S,E in relations:
            key=(len(P),tuple(sorted(S)));B.pay('guard_affine_relation')
            if key not in bank:bank[key]=affine_rows(len(P),S,B)
            A=bank[key]
            if A is None:ok=False;break
            R.extend((sum(1<<P[i] for i in bits(a)),b) for a,b in A)
    if ok:
        x=affine_point(n,R,B)
        if x is None:return None
        if valid(x):B.pay('guard_affine_exit');return x
        return None
    # Joint, not independent, renaming. Prime local clauses preserve all Horn gauges.
    bank={};clauses=list(C)
    for P,S,E in relations:
        key=(len(P),tuple(sorted(S)));B.pay('guard_prime_relation')
        if key not in bank:bank[key]=prime_cnf(len(P),S,B)
        clauses.extend(tuple((P[i],b) for i,b in c) for c in bank[key])
    x=horn_point(n,clauses,B)
    if x is not None and valid(x):B.pay('guard_horn_exit');return x
    if rechart:
        q=affine_rechart(n,C,relations,B)
        if q is not None:
            d,u,V,H=q
            assert d<n
            y=consumer_point(d,[],H,B,rechart=True)
            if y is not None:
                x=rechart_lift(u,V,y,B)
                if valid(x):B.pay('guard_hull_exit');return x
    return None
