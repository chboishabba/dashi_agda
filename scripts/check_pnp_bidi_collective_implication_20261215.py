"""Exact collective implication meet, original incidence; all caps remain UNKNOWN."""
import collections, json, random, sys, time
from pathlib import Path
from check_pnp_bidi_star_transport_20261215 import replay as replay_star
from check_pnp_bidi_star_projection_20261215 import bits,ids
P=Path(__file__).resolve().parent

def clause(g,p):return tuple(sorted([2*j for j in ids(g)]+[2*j+1 for j in ids(p)]))
@__import__("functools").lru_cache(maxsize=30000)
def masks(c):
    return bits(l//2 for l in c if not l&1),bits(l//2 for l in c if l&1)

def project(c,A,Y):
    neg,pos=masks(c)
    if neg&~(A|Y) or pos&Y:return None
    d=tuple(sorted([2*j for j in ids(neg&A)]+[2*j+1 for j in ids(pos&A)]))
    return d,()


class Source:
    def __init__(self,C,n):
        assert all(len(c)==3 and len(set(c))==3 and all(0<=r<n for r in c) for c in C)
        self.C=C;self.n=n;self.m=len(C);self.M=[bits(c) for c in C]
        self.post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)]
        self.conf=[self.post[a]|self.post[b]|self.post[c] for a,b,c in C]
        self.rows=[clause(0,p) for p in self.post]

def collective(src,A,Y,inventory,mode,T):
    # Unit and empty clauses are handled outside; graph contains only binary
    # projected clauses and exact original overlap implications.
    domains=[];seen_domains=set();V=list(ids(A));adj={l:{} for j in V for l in (2*j,2*j+1)}
    def edge(u,v,k):
        if v not in adj[u]:adj[u][v]=k;T['edges']+=1
    for k,c in enumerate(inventory):
        T['scans']+=1;p=project(c,A,Y)
        if p is None:continue
        d,e=p
        if len(d)<2:return dict(kind='unit',index=k,literal=d[0] if d else None)
        if mode!='unit' and d not in seen_domains:domains.append((k,d));seen_domains.add(d)
        if len(d)==2 and mode!='unit':
            a,b=d;edge(a^1,b,k);edge(b^1,a,k)
    if mode=='unit':return None
    # No projected binary demand means conflicts alone cannot yield a path
    # between two positive literals; common consequences can still be useful.
    for j in V:
        for k in ids(src.conf[j]&A&~(1<<j)):edge(2*j+1,2*k,-1)
    T['graphCalls']+=1
    # Tarjan SCC, with components in reverse topological order.
    index={};low={};stack=[];on=set();component={};groups=[]
    def visit(u):
        index[u]=low[u]=len(index);stack.append(u);on.add(u)
        for v in adj[u]:
            if v not in index:visit(v);low[u]=min(low[u],low[v])
            elif v in on:low[u]=min(low[u],index[v])
        if low[u]==index[u]:
            g=[]
            while True:
                v=stack.pop();on.remove(v);component[v]=len(groups);g.append(v)
                if v==u:break
            groups.append(g)
    for u in adj:
        if u not in index:visit(u)
    reach=[]
    for i,g in enumerate(groups):
        r=bits(g);nexts={component[v] for u in g for v in adj[u] if component[v]!=i}
        for k in nexts:assert k<i;r|=reach[k];T['unions']+=1
        reach.append(r)
    def path(u,v):
        prev={u:None};q=collections.deque([u])
        while v not in prev:
            a=q.popleft()
            for b,k in adj[a].items():
                if b not in prev:prev[b]=(a,k);q.append(b)
        out=[];b=v
        while b!=u:
            a,k=prev[b];out.append([a,b,k]);b=a
        return out[::-1]
    for j in V:
        a=2*j;b=a+1
        if component[a]==component[b]:return dict(kind='cycle',literal=None,paths=[path(a,b),path(b,a)],start=a)
    # A path p -> not p forces not p.
    forced=[]
    for j in V:
        for u in (2*j,2*j+1):
            if reach[component[u]]>>(u^1)&1:
                e=dict(kind='path',literal=u^1,paths=[path(u,u^1)])
                if u&1:forced.append(e)
                elif not forced:return e
                if len(forced)>=32:break
        if len(forced)>=32:break
    if forced:return forced[0] if len(forced)==1 else dict(kind='batch',steps=forced)
    if mode=='binary':return None
    if mode=='collapse':
        blocked=False;derived=[];seen_binary=set()
        for k,d in sorted(domains,key=lambda a:(len(a[1]),a[0])):
            if len(d)<=2:continue
            dm=bits(d);T['absorptionChecks']+=1
            # Entailed by the binary graph: not a -> b, with a,b in D.
            if any(reach[component[l^1]]&dm for l in d):continue
            blocked=True
            # Representatives of maximal SCCs in the clause's implication order.
            rep={}
            for l in d:rep.setdefault(component[l],l)
            rm=bits(rep.values());kept=[l for i,l in rep.items() if not (reach[i]&rm&~(1<<l))]
            if len(kept)<=2 and tuple(sorted(kept)) not in seen_binary:
                seen_binary.add(tuple(sorted(kept)));assert kept and len(kept)<len(d)
                paths=[]
                for l in d:
                    if l in kept:continue
                    q=next(h for h in kept if reach[component[l]]>>h&1)
                    paths.append([l,q,path(l,q)])
                derived.append(dict(kind='absorb',index=k,keep=sorted(kept),reductions=paths))
                if len(derived)>=64:break
        if derived:return dict(kind='absorb-batch',steps=derived)
        if not blocked:
            # SCC order is sink-first; this assignment satisfies all binary edges.
            W=sorted(set(ids(Y))|{j for j in V if component[2*j+1]<component[2*j]})
            assert all(any((l//2 in W)==bool(l&1) for l in c) for c in inventory)
            assert sorted(r for j in W for r in src.C[j])==list(range(src.n))
            return dict(kind='terminal',witness=W)
    # Wide disjunction: a consequence shared by every possible payer is forced.
    # Binary source clauses also participate (all common consequences valid).
    for k,d in sorted(domains,key=lambda a:(len(a[1]),a[0])):
        common=reach[component[d[0]]]
        for l in d[1:]:common&=reach[component[l]];T['intersections']+=1
        if common:
            # Prefer positive forced payment, otherwise negative exclusion.
            q=min(ids(common),key=lambda v:(not(v&1),v))
            return dict(kind='meet',literal=q,index=k,paths=[path(l,q) for l in d])
    return None

def verify_step(C,A,Y,inventory,e):
    # Independent set/literal checker: no SCC or reachability implementation.
    A=set(A);Y=set(Y);S=list(map(set,C));escaped=set()
    def residual(k):
        assert 0<=k<len(inventory);c=inventory[k];live=set();out=set()
        for l in c:
            j=l//2
            if j in A:live.add(l)
            else:
                assert (j in Y)!=bool(l&1)
                out.add(l)
        escaped.update(out);return live
    def path(p,u,v):
        for a,b,k in p:
            assert a==u and a//2 in A and b//2 in A
            if k==-1:assert a%2==1 and b%2==0 and a//2!=b//2 and S[a//2]&S[b//2]
            else:assert residual(k)=={a^1,b} and a^1!=b
            u=b
        assert u==v
    kind=e['kind']
    if kind=='absorb':
        d=residual(e['index']);keep=set(e['keep']);assert 0<len(keep)<=2 and keep<d
        assert len(e['reductions'])==len(d-keep) and {l for l,q,p in e['reductions']}==d-keep
        for l,q,p in e['reductions']:assert q in keep;path(p,l,q)
        return tuple(sorted(escaped|keep))
    q=e['literal']
    if kind=='unit':assert residual(e['index'])==({q} if q is not None else set())
    elif kind=='path':assert q is not None and len(e['paths'])==1;path(e['paths'][0],q^1,q)
    elif kind=='cycle':
        a=e['start'];assert q is None and len(e['paths'])==2;path(e['paths'][0],a,a^1);path(e['paths'][1],a^1,a)
    elif kind=='meet':
        d=sorted(residual(e['index']));assert q is not None and len(d)==len(e['paths']) and d
        for l,p in zip(d,e['paths']):path(p,l,q)
    else:raise AssertionError(kind)
    if q is not None:assert q//2 in A;escaped.add(q)
    return tuple(sorted(escaped))

def solve(src,bank,pins,inventory,priority=(),mode='meet',cap=3000,seconds=12):
    start=time.monotonic();C=src.C;B=bits(bank);prio=set(priority);inventory=list(dict.fromkeys(inventory));known=set(inventory);initial=len(inventory);events=[];trace=[]
    T=dict(nodes=0,units=0,negative=0,positive=0,refusals=0,scans=0,edges=0,graphCalls=0,unions=0,intersections=0,paths=0,meets=0,cycles=0,learned=0,reuse=0,bestDepth=0,absorbed=0,terminals=0,absorptionChecks=0)
    def go(U,A,Y,parent=-1,choice=-1):
        if T['nodes']>=cap or time.monotonic()-start>=seconds:return 'UNKNOWN',None
        i=len(trace);a=dict(parent=parent,choice=choice,first=len(events),children=[]);trace.append(a);T['nodes']+=1
        def end(s,w=None):a['status']=s;a.setdefault('end',len(events));return s,w
        while U:
            T['bestDepth']=max(T['bestDepth'],len(Y))
            if time.monotonic()-start>=seconds:return end('UNKNOWN')
            D,r=min(((src.post[r]&A,r) for r in ids(U)),key=lambda v:(v[0].bit_count(),v[1]))
            if not D:a['emptyRow']=r;return end('REFUSED')
            if D.bit_count()==1:
                j=D.bit_length()-1;events.append(dict(kind='row',row=r,j=j));T['units']+=1;Y=Y+[j];U^=src.M[j];A&=~src.conf[j];continue
            e=collective(src,A,bits(Y),inventory,'meet' if mode=='learn' else mode,T)
            if e is None:break
            if e['kind']=='terminal':
                T['terminals']+=1;w=e['witness'];T['bestDepth']=max(T['bestDepth'],len(w));events.append(e);return end('WITNESS',w)
            if e['kind']=='absorb-batch':
                for step in e['steps']:
                    c=verify_step(C,ids(A),Y,inventory,step);assert c not in known
                    known.add(c);inventory.append(c);step['learned']=list(c);T['learned']+=1;T['absorbed']+=1
                events.append(e);continue
            if e['kind']=='batch':
                dead=0
                for step in e['steps']:
                    q=step['literal'];assert not q&1 and A>>(q//2)&1;dead|=1<<(q//2);T['paths']+=1;T['negative']+=1
                    if mode=='learn':
                        c=verify_step(C,ids(A),Y,inventory,step)
                        if c not in known:known.add(c);inventory.append(c);step['learned']=list(c);T['learned']+=1
                events.append(e);A&=~dead;continue
            q=e['literal'];k=e['kind'];T[{'unit':'units','path':'paths','meet':'meets','cycle':'cycles'}[k]]+=1
            if k=='unit' and e['index']>=initial:T['reuse']+=1
            if mode=='learn' and k!='unit':
                c=verify_step(C,ids(A),Y,inventory,e)
                if c not in known:known.add(c);inventory.append(c);e['learned']=list(c);T['learned']+=1
            events.append(e)
            if q is None:T['refusals']+=1;return end('REFUSED')
            j=q//2
            if q&1:Y=Y+[j];U^=src.M[j];A&=~src.conf[j];T['positive']+=1
            else:A&=~(1<<j);T['negative']+=1
        if not U:T['bestDepth']=max(T['bestDepth'],len(Y));return end('WITNESS',Y)
        a['pivot']=r;a['end']=len(events)
        for j in sorted(ids(D),key=lambda j:(j not in prio,j)):
            k=len(trace);z,w=go(U^src.M[j],A&~src.conf[j],Y+[j],i,j)
            if len(trace)>k:a['children'].append(k)
            if z!='REFUSED':return end(z,w)
        return end('REFUSED')
    U=(1<<src.n)-1;A=B
    for j in pins:assert A>>j&1 and U&src.M[j]==src.M[j];U^=src.M[j];A&=~src.conf[j]
    status,w=go(U,A,list(pins));return dict(mode=mode,status=status,witness=w,pins=list(pins),T=T,events=events,trace=trace,seconds=time.monotonic()-start)

def replay(C,n,bank,inventory,z):
    S=list(map(set,C));P=[{j for j,c in enumerate(S) if r in c} for r in range(n)];inventory=list(dict.fromkeys(inventory));known=set(inventory);events=z['events'];tr=z['trace'];cursor=0;used=set();T=dict(nodes=0,events=0,pathEdges=0,learned=0,open=0)
    def go(i,U,A,Y,parent,choice):
        nonlocal cursor
        assert i not in used;used.add(i);a=tr[i];assert a['parent']==parent and a['choice']==choice and a['first']==cursor;assert all(S[j]<=U for j in A);T['nodes']+=1;stop=False
        while cursor<a['end']:
            assert not stop;e=events[cursor];cursor+=1;T['events']+=1
            if e['kind']=='terminal':
                w=e['witness'];assert len(w)==len(set(w)) and set(Y)<=set(w)<=A|set(Y)
                assert sorted(r for j in w for r in C[j])==list(range(n));assert all(any((l//2 in w)==bool(l&1) for l in c) for c in inventory)
                U=set();A=set();Y=w;assert cursor==a['end'];continue
            if e['kind']=='absorb-batch':
                for step in e['steps']:
                    c=verify_step(C,A,Y,inventory,step);assert c not in known and tuple(step['learned'])==c;inventory.append(c);known.add(c);T['learned']+=1;T['pathEdges']+=sum(len(p) for l,q,p in step['reductions'])
                continue
            if e['kind']=='batch':
                dead=set()
                for step in e['steps']:
                    q=step['literal'];assert q%2==0 and q//2 in A-dead;dead.add(q//2);c=verify_step(C,A,Y,inventory,step);T['pathEdges']+=sum(len(p) for p in step['paths'])
                    if z['mode']=='learn' and c not in known:assert tuple(step['learned'])==c;inventory.append(c);known.add(c);T['learned']+=1
                    else:assert 'learned' not in step
                A-=dead;continue
            if e['kind']=='row':j=e['j'];assert e['row'] in U and P[e['row']]&A=={j};q=2*j+1
            else:
                c=verify_step(C,A,Y,inventory,e);q=e['literal'];T['pathEdges']+=sum(len(p) for p in e.get('paths',[]))
                if z['mode']=='learn' and e['kind']!='unit' and c not in known:
                    assert tuple(e['learned'])==c;inventory.append(c);known.add(c);T['learned']+=1
                else:assert 'learned' not in e
            if q is None:stop=True;continue
            j=q//2;assert j in A
            if q&1:Y=Y+[j];U=U-S[j];A={k for k in A if not S[k]&S[j]}
            else:A=A-{j}
        status=a['status'];w=None
        if 'pivot' in a:
            assert not stop and a['pivot'] in U;D=P[a['pivot']]&A;seen=set();last=None
            for k in a['children']:
                j=tr[k]['choice'];assert j in D-seen and last not in ('WITNESS','UNKNOWN');seen.add(j);last,w=go(k,U-S[j],{h for h in A if not S[h]&S[j]},Y+[j],i,j)
            if status=='REFUSED':assert seen==D and last=='REFUSED'
            elif status=='WITNESS':assert last=='WITNESS'
            else:assert status=='UNKNOWN' and last!='WITNESS' and (last=='UNKNOWN' or seen!=D)
        else:
            assert not a['children']
            if status=='REFUSED':assert stop or ('emptyRow' in a and a['emptyRow'] in U and not P[a['emptyRow']]&A)
            elif status=='WITNESS':assert not U and not stop;w=Y
            else:assert status=='UNKNOWN' and not stop
        T['open']+=status=='UNKNOWN';return status,w
    U=set(range(n));A=set(bank);Y=[]
    for j in z['pins']:assert j in A and S[j]<=U;Y.append(j);U-=S[j];A={h for h in A if not S[h]&S[j]}
    if tr:assert go(0,U,A,Y,-1,-1)==(z['status'],z['witness'])
    else:assert z['status']=='UNKNOWN' and z['witness'] is None
    assert cursor==len(events) and len(used)==len(tr);return T

def actual():
    C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());d=json.loads((P/'conditioned.json').read_text());old=json.loads((P/'selected_proofs.json').read_text())['clauses'];src=Source(C,192);E=src.rows+[clause(0,bits(e)) for e in old];h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593
    for tag,B in [('full',range(len(C))),('conditioned',d['bank'])]:
        z=json.loads((P/(tag+'-transport-10k.json')).read_text());replay_star(C,192,B,z,old)
        for e in z['events']:E.extend(clause(bits(g),bits(p)) for g,p in e.get('learned',[]))
    return src,X,d,list(dict.fromkeys(E))

def controls():
    rng=random.Random(3691597);T=dict(sources=0,subsets=0,comparisons=0,learned=0,implications=0,paths=0,meets=0,cycles=0,absorbed=0,terminals=0)
    for _ in range(250):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];s=Source(C,n);B={j for j in range(len(C)) if rng.randrange(5)};full=[]
        for a in range(1<<len(C)):
            T['subsets']+=1;W=set(ids(a))
            if sorted(r for j in W for r in C[j])==list(range(n)):full.append(W)
        E=s.rows.copy()
        for k in range(6):
            c=tuple(sorted({rng.randrange(2*len(C)) for _ in range(rng.randint(1,4))}))
            if all(any((l//2 in W)==bool(l&1) for l in c) for W in full):E.append(c)
        for mode in ('unit','binary','meet','learn','collapse'):
            z=solve(s,B,[],E,mode=mode,cap=10000,seconds=5);assert z['status']==('WITNESS' if any(w<=B for w in full) else 'REFUSED'),z;v=replay(C,n,B,E,z);T['comparisons']+=1;T['learned']+=v['learned']
            for k in ('paths','meets','cycles','absorbed','terminals'):T[k]+=z['T'][k]
            for e in [f for event in z['events'] for f in (event['steps'] if event['kind'] in ('batch','absorb-batch') else [event])]:
                if 'learned' in e:
                    for W in full:assert any((l//2 in W)==bool(l&1) for l in e['learned']);T['implications']+=1
            assert solve(s,B,[],E,mode=mode,cap=0)['status']=='UNKNOWN'
        T['sources']+=1
    return T
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
    s,X,d,E=actual();mode,tag=sys.argv[1:3];B=d['bank'] if tag=='conditioned' else range(s.m);pins=d['pins'] if tag=='conditioned' else [];z=solve(s,B,pins,E,X,mode,int(sys.argv[3]),float(sys.argv[4]));z['replay']=replay(s.C,s.n,B,E,z);print(json.dumps(z))
