"""Exact binary-background projection to compatible irreducible demands.
Original clause provenance is supplied and replayed by the archived owners.
All capped searches remain UNKNOWN; no general polynomial claim.
"""
import collections,itertools,json,random,sys,time
from pathlib import Path
from check_pnp_bidi_collective_implication_20261215 import Source,actual,project,bits,ids,replay,solve
from check_pnp_bidi_collective_campaign_20261215 import frontier
from check_pnp_bidi_collective_sat_weld_20261215 import acquired
P=Path(__file__).resolve().parent

def graph(src,A,Y,E):
    adj={l:set() for j in ids(A) for l in (2*j,2*j+1)};wide=[];empty=False
    for c in E:
        p=project(c,A,Y)
        if p is None:continue
        d=p[0]
        if not d:empty=True
        elif len(d)==1:adj[d[0]^1].add(d[0])
        elif len(d)==2:
            a,b=d;adj[a^1].add(b);adj[b^1].add(a)
        else:wide.append(d)
    for j in ids(A):
        for k in ids(src.conf[j]&A&~(1<<j)):adj[2*j+1].add(2*k)
    return adj,wide,empty

def scc(adj):
    index={};low={};stack=[];on=set();comp={};groups=[]
    def visit(u):
        index[u]=low[u]=len(index);stack.append(u);on.add(u)
        for v in adj[u]:
            if v not in index:visit(v);low[u]=min(low[u],low[v])
            elif v in on:low[u]=min(low[u],index[v])
        if low[u]==index[u]:
            g=[]
            while True:
                v=stack.pop();on.remove(v);comp[v]=len(groups);g.append(v)
                if v==u:break
            groups.append(g)
    for u in adj:
        if u not in index:visit(u)
    reach=[]
    for i,g in enumerate(groups):
        r=bits(g)
        for k in {comp[v] for u in g for v in adj[u] if comp[v]!=i}:
            assert k<i;r|=reach[k]
        reach.append(r)
    return comp,{u:reach[comp[u]] for u in adj}

def core(wide,R):
    # Entailment, impossible literals, equivalent choices, implication absorption,
    # then ordinary subset domination. Canonical minimum literal per local SCC.
    D=[]
    for w in wide:
        mask=bits(w)
        if any(R[a^1]&mask for a in w):continue
        rep={}
        for a in sorted(w):
            if not R[a]>>(a^1)&1:rep.setdefault(R[a],a)
        mask=bits(rep.values());keep=[a for r,a in rep.items() if not r&mask&~(1<<a)]
        D.append(bits(keep))
    out=[]
    for d in sorted(set(D),key=lambda d:(d.bit_count(),d)):
        if not any(q&d==q for q in out):out.append(d)
    return tuple(out)

def components(D,bad):
    # Union demands whenever ANY pair of their choices is incompatible.
    # Shared compatible choices do not create a dependency.
    parent=list(range(len(D)));post={}
    def root(i):
        while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
        return i
    def join(i,j):
        a,b=root(i),root(j)
        if a!=b:parent[b]=a
    for i,d in enumerate(D):
        for a in ids(d):post.setdefault(a,[]).append(i)
    for a,I in post.items():
        if bad[a]:
            for i in I[1:]:join(I[0],i)
        for b in ids(bad[a]):
            if b in post:join(I[0],post[b][0])
    G={}
    for i,d in enumerate(D):G.setdefault(root(i),[]).append(d)
    return sorted((tuple(g) for g in G.values()),key=lambda g:(len(g),g))

def restrict(D,a,bad):
    return tuple(sorted(set(d&~bad[a] for d in D if not d>>a&1),key=lambda d:(d.bit_count(),d)))

def run(src,A,Y,E,cap=1000,seconds=2,factor=True):
    t=time.monotonic();adj,wide,empty=graph(src,A,Y,E);comp,R=scc(adj)
    T=dict(nodes=0,memoHits=0,choices=0,graphEdges=sum(map(len,adj.values())),live=A.bit_count(),wide=len(wide),core=0,coreLiterals=0,components=0,largest=0,solvedComponents=0,proofRecords=0)
    D=();G=[];results=[];W=None
    if empty or any(comp[a]==comp[a^1] for a in adj):status='REFUSED';reason='binary'
    else:
        D=core(wide,R);L=bits(a for d in D for a in ids(d));bad={a:bits(b^1 for b in ids(R[a]))&L for a in ids(L)}
        T['core']=len(D);T['coreLiterals']=L.bit_count();G=components(D,bad) if factor else ([D] if D else [])
        T['components']=len(G);T['largest']=max(map(len,G),default=0);status='WITNESS';reason='core';selected=[]
        for group in G:
            proof=[];memo={}
            def search(state):
                if not state:return 'WITNESS',[]
                if state in memo:T['memoHits']+=1;return 'REFUSED',memo[state]
                if T['nodes']>=cap or time.monotonic()-t>=seconds:return 'UNKNOWN',None
                T['nodes']+=1;d=state[0];children=[]
                if d:
                    for a in ids(d):
                        T['choices']+=1;s,w=search(restrict(state,a,bad))
                        if s=='WITNESS':return s,[a]+w
                        if s=='UNKNOWN':return s,None
                        children.append(w)
                k=len(proof);proof.append(dict(state=[list(ids(d)) for d in state],children=children));memo[state]=k
                return 'REFUSED',k
            s,w=search(group);results.append(dict(status=s,result=w,proof=proof));T['proofRecords']+=len(proof)
            if s!='WITNESS':status=s;break
            selected+=w;T['solvedComponents']+=1
        if status=='WITNESS':
            for a in selected:adj[a^1].add(a)
            comp,_=scc(adj);assert all(comp[a]!=comp[a^1] for a in adj)
            W=sorted(set(ids(Y))|{j for j in ids(A) if comp[2*j+1]<comp[2*j]})
            assert sorted(r for j in W for r in src.C[j])==list(range(src.n))
            assert all(any((l//2 in W)==bool(l&1) for l in c) for c in E)
    return dict(status=status,reason=reason,witness=W,T=T,core=[list(ids(d)) for d in D],groups=[[list(ids(d)) for d in g] for g in G],results=results,seconds=time.monotonic()-t,factor=factor)

def verify(C,n,A,Y,E,z):
    # Independent literal-set graph construction and BFS. Replay all completed
    # refusal records, even those in capped calls; never infer refusal from cap.
    A=set(ids(A));Y=set(ids(Y));S=list(map(set,C));adj={l:set() for j in A for l in (2*j,2*j+1)};wide=[];empty=False
    for c in E:
        if any(l//2 not in A and ((l//2 in Y)==bool(l&1)) for l in c):continue
        d={l for l in c if l//2 in A}
        if not d:empty=True
        elif len(d)<=2:
            a=min(d);b=max(d);adj[a^1].add(b);adj[b^1].add(a)
        else:wide.append(d)
    for j,k in itertools.combinations(sorted(A),2):
        if S[j]&S[k]:adj[2*j+1].add(2*k);adj[2*k+1].add(2*j)
    R={}
    for a in adj:
        q=[a];seen={a}
        for b in q:
            for c in adj[b]-seen:seen.add(c);q.append(c)
        R[a]=seen
    contrad=empty or any(a^1 in R[a] and a in R[a^1] for a in R)
    if z['reason']=='binary':assert contrad and z['status']=='REFUSED';return dict(records=0,binary=1)
    assert not contrad
    ds=[]
    for d in wide:
        if any(R[a^1]&d for a in d):continue
        v={a for a in d if a^1 not in R[a]};keep=set()
        for a in v:
            if not any(b!=a and (a not in R[b] or b<a) for b in R[a]&v):keep.add(a)
        ds.append(frozenset(keep))
    D={d for d in ds if not any(q<d for q in ds)};assert D=={frozenset(d) for d in z['core']}
    G=[tuple(frozenset(d) for d in g) for g in z['groups']];assert set(d for g in G for d in g)==D and sum(map(len,G))==len(D)
    for g,h in itertools.combinations(G,2):assert all(b^1 not in R[a] for d in g for e in h for a in d for b in e)
    def restrict_set(state,a):return frozenset(frozenset(b for b in d if b^1 not in R[a]) for d in state if a not in d)
    records=0;last=None;chosen=[]
    for g,v in zip(G,z['results']):
        assert last in (None,'WITNESS');last=v['status'];proof=[]
        for p in v['proof']:
            state=frozenset(frozenset(d) for d in p['state']);assert state
            d=frozenset(p['state'][0]);assert d in state and len(p['children'])==len(d)
            for a,k in zip(sorted(d),p['children']):assert 0<=k<len(proof) and proof[k]==restrict_set(state,a)
            proof.append(state);records+=1
        if last=='REFUSED':assert proof[v['result']]==frozenset(g)
        elif last=='WITNESS':
            w=v['result'];assert all(set(w)&d for d in g) and all(b^1 not in R[a] for a in w for b in w);chosen+=w
        else:assert last=='UNKNOWN' and v['result'] is None
    assert len(z['results'])<=len(G)
    if z['status']=='WITNESS':
        assert len(z['results'])==len(G) and last in (None,'WITNESS');w=z['witness'];assert Y<=set(w)<=A|Y and all((a//2 in w)==bool(a&1) for a in chosen)
        assert sorted(r for j in w for r in C[j])==list(range(n));assert all(any((l//2 in w)==bool(l&1) for l in c) for c in E)
    else:assert last==z['status'] and z['witness'] is None
    return dict(records=records,binary=0)

def controls():
    rng=random.Random(3692026);T=collections.Counter()
    for _ in range(250):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];s=Source(C,n);A=bits(j for j in range(s.m) if rng.randrange(5));E=s.rows;full=[]
        for b in range(1<<s.m):
            T['subsets']+=1;w=list(ids(b))
            if sorted(r for j in w for r in C[j])==list(range(n)):full.append(b)
        for i in range(5):
            c=tuple(sorted({rng.randrange(2*s.m) for _ in range(rng.randint(1,5))}))
            if all(any(bool(b>>(l//2)&1)==bool(l&1) for l in c) for b in full):E.append(c)
        for factor in (False,True):
            z=run(s,A,0,E,10000,3,factor);v=verify(C,n,A,0,E,z);assert z['status']==('WITNESS' if any(not b&~A for b in full) else 'REFUSED');T['comparisons']+=1;T[z['status']]+=1;T['records']+=v['records'];T['split']+=z['T']['components']>1
            z=run(s,A,0,E,0,3,factor);verify(C,n,A,0,E,z);assert z['status'] in ('UNKNOWN','REFUSED','WITNESS');T['zeroSearch']+=1
        T['sources']+=1
    return dict(T)

def campaign(tag):
    s,X,d,E=actual();F=acquired(s,X,d,E);old=json.loads((P/'selected_proofs.json').read_text())['clauses'];B=d['bank'] if tag=='conditioned' else range(s.m);pins=d['pins'] if tag=='conditioned' else [];A=bits(B)
    for j in pins:A&=~s.conf[j]
    scopes=[dict(node=-1,choice=None,Y=pins,A=list(ids(A)))]+frontier(s,B,json.loads((P/(tag+'-transport-10k.json')).read_text()),old);out=[]
    scopes=[scopes[0]]+sorted(scopes[1:],key=lambda q:(len(q['A']),q['node'],-1 if q['choice'] is None else q['choice']))[:(1 if tag=='full' else 9)]
    for q in scopes:
        A=bits(q['A']);Y=bits(q['Y']);record=dict(scope=q)
        for mode,H,factor in [('base',E,True),('augmented',E+F,True),('monolithic',E+F,False)]:
            z=run(s,A,Y,H,50,2,factor);v=verify(s.C,s.n,A,Y,H,z);record[mode]=z;record[mode]['replay']=v
        out.append(record)
    (P/f'{tag}-core-final.json').write_text(json.dumps(out));return {mode:dict(scopes=len(out),statuses=dict(collections.Counter(r[mode]['status'] for r in out)),nodes=sum(r[mode]['T']['nodes'] for r in out),components=sum(r[mode]['T']['components'] for r in out),split=sum(r[mode]['T']['components']>1 for r in out),records=sum(r[mode]['replay']['records'] for r in out),seconds=sum(r[mode]['seconds'] for r in out),root=out[0][mode]['T']) for mode in ('base','augmented','monolithic')}

if __name__=='__main__':
    sys.setrecursionlimit(10000)
    print(json.dumps(controls() if sys.argv[1]=='test' else campaign(sys.argv[1])),flush=True)
