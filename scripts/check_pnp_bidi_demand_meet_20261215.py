# Johl Brown / DASHI; ChatGPT-assisted. Exact original demand meets.
# Classical support propagation, clause resolution and clique incompatibility.
import json, random, sys, time
from pathlib import Path
from check_pnp_bidi_star_projection_20261215 import bits,ids
from check_pnp_bidi_star_transport_20261215 import replay as replay_star
P=Path(__file__).resolve().parent

def inventory(C,n,old,logs):
    out=[(0,bits(j for j,c in enumerate(C) if r in c)) for r in range(n)]
    out+= [(0,bits(e)) for e in old]
    for z in logs:
        for e in z['events']:
            out.extend((bits(g),bits(p)) for g,p in e.get('learned',[]))
    return list(dict.fromkeys(out))

def solve(C,n,bank,clauses,pins=(),priority=(),mode='meet',cap=10000,seconds=30):
    t=time.monotonic();M=[bits(c) for c in C];m=len(C);B=bits(bank);post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[post[a]|post[b]|post[c] for a,b,c in C];priority=set(priority);tr=[];events=[]
    assert all(g.bit_count()<=1 for g,p in clauses)
    # Only clauses whose guard can occur in the fixed bank are relevant.
    active0=[];by={}
    for i,(g,p) in enumerate(clauses):
        if not g:active0.append(i)
        elif g&B:by.setdefault(g.bit_length()-1,[]).append(i)
    T=dict(nodes=0,rounds=0,forced=0,deleted=0,meetDeleted=0,conditionalDeleted=0,merges=0,empty=0,domainScans=0,commonChecks=0,pairChecks=0,guardChecks=0,indexVisits=0,demandBranches=0,bestDepth=0)
    def go(U,A,Y,parent=-1,choice=-1):
        if T['nodes']>=cap or time.monotonic()-t>=seconds:return 'UNKNOWN',None
        i=len(tr);a=dict(parent=parent,choice=choice,first=len(events),children=[]);tr.append(a);T['nodes']+=1
        def end(status,w=None):a['status']=status;a.setdefault('end',len(events));return status,w
        while U:
            T['rounds']+=1;T['bestDepth']=max(T['bestDepth'],len(Y))
            if time.monotonic()-t>=seconds:return end('UNKNOWN')
            y=bits(Y);D,r=min(((post[r]&A,r) for r in ids(U)),key=lambda x:(x[0].bit_count(),x[1]))
            if not D:a['emptyRow']=r;T['empty']+=1;return end('REFUSED')
            if D.bit_count()==1:
                j=D.bit_length()-1;events.append(dict(kind='unit',row=r,j=j));Y=Y+[j];U^=M[j];A&=~conf[j];T['forced']+=1;continue
            if mode=='base':break
            # Represent active scoped domains by a union of original demand IDs.
            # Intersection of these restricted positive sets is the current domain.
            # Positive requirements already paid by the prefix are not included.
            active=active0+[i for j in Y for i in by.get(j,())];domains={}
            for k in active:
                T['domainScans']+=1;g,p=clauses[k]
                if p&y:continue
                d=p&A
                if not d:events.append(dict(kind='empty',reason=[k]));T['empty']+=1;return end('REFUSED')
                domains.setdefault(d,(k,))
            if mode=='unit':
                ordered=sorted(domains,key=lambda d:(d.bit_count(),d))
                if ordered and ordered[0].bit_count()==1:
                    d=ordered[0];j=d.bit_length()-1;events.append(dict(kind='force',reason=list(domains[d]),j=j));Y=Y+[j];U^=M[j];A&=~conf[j];T['forced']+=1;continue
            else:
                # Subset-dominated demands can be dropped within this residual.
                ds=[]
                for d in sorted(domains,key=lambda d:(d.bit_count(),d)):
                    if not any(q&d==q for q,_,_ in ds):
                        f=A
                        for j in ids(d):f&=conf[j];T['commonChecks']+=1
                        ds.append((d,domains[d],f))
                # If all cross choices collide unless equal, two payments must coincide.
                # Replace both domains with their intersection, keeping the proof tree.
                while True:
                    found=False
                    buckets={}
                    if mode in ('indexed','demand'):
                        for k,(d,_,_) in enumerate(ds):buckets.setdefault((d&-d).bit_length()-1,[]).append(k)
                    for i0,(d,rs,f) in enumerate(ds):
                        if mode in ('indexed','demand'):
                            possible=[]
                            for j in ids(f):T['indexVisits']+=1;possible.extend(k for k in buckets.get(j,()) if k>i0)
                            candidate_indices=sorted(possible)
                        else:candidate_indices=range(i0+1,len(ds))
                        for i1 in candidate_indices:
                            q,ts,h=ds[i1];T['pairChecks']+=1
                            if q&~f:continue
                            e=d&q;reason=(list(rs),list(ts));events.append(dict(kind='meet',left=reason[0],right=reason[1],domain=list(ids(e))));T['merges']+=1
                            # Derived reason is an explicit prior meet event ID.
                            new=(-len(events),)
                            if not e:T['empty']+=1;return end('REFUSED')
                            z=A
                            for j in ids(e):z&=conf[j];T['commonChecks']+=1
                            ds=[v for k,v in enumerate(ds) if k not in (i0,i1) and e&v[0]!=e]+[(e,new,z)];found=True;break
                        if found:break
                    if not found:break
                # Exact support of every mandatory common-payment domain.
                deleted=False
                for d,rs,f in sorted(ds,key=lambda z:(z[0].bit_count(),z[0])):
                    if d.bit_count()==1:
                        j=d.bit_length()-1;events.append(dict(kind='force',reason=list(rs),j=j));Y=Y+[j];U^=M[j];A&=~conf[j];T['forced']+=1;deleted=True;break
                    bad=f&~d&A
                    if bad:
                        events.append(dict(kind='delete',reason=list(rs),removed=list(ids(bad))));A&=~bad;T['deleted']+=bad.bit_count();T['meetDeleted']+=bad.bit_count() if rs[0]<0 else 0;deleted=True;break
                if deleted:continue
            # A live negative guard j is itself impossible if every potential
            # payment is blocked by j (or absent). This tests all learned guards.
            bad=[]
            for j in ids(A):
                for k in by.get(j,()):
                    T['guardChecks']+=1;g,p=clauses[k]
                    if p&y or p&(A&(~conf[j]|(1<<j))):continue
                    bad.append((j,k));break
            if bad:
                events.append(dict(kind='guard-delete',reasons=bad));A&=~bits(j for j,k in bad);T['conditionalDeleted']+=len(bad);continue
            break
        if not U:T['bestDepth']=max(T['bestDepth'],len(Y));return end('WITNESS',Y)
        # The pivot is recomputed on the actual contracted bank.
        D,r=min(((post[r]&A,r) for r in ids(U)),key=lambda x:(x[0].bit_count(),x[1]));a['pivot']=r;a['end']=len(events)
        if mode=='demand' and ds:
            d,rs,f=min(ds,key=lambda v:(v[0].bit_count(),v[0]))
            if d.bit_count()<D.bit_count():
                D=d;a['demandPivot']=list(rs);T['demandBranches']+=1
        earlier=0
        for j in sorted(ids(D),key=lambda j:(j not in priority,j)):
            k=len(tr);status,w=go(U^M[j],A&~conf[j]&~earlier,Y+[j],i,j)
            if 'demandPivot' in a:earlier|=1<<j
            if len(tr)>k:a['children'].append(k)
            if status!='REFUSED':return end(status,w)
        return end('REFUSED')
    U=(1<<n)-1;A=B
    for j in pins:assert A>>j&1 and U&M[j]==M[j];U^=M[j];A&=~conf[j]
    status,W=go(U,A,list(pins));return dict(mode=mode,status=status,witness=W,pins=list(pins),T=T,events=events,trace=tr,seconds=time.monotonic()-t)

def replay(C,n,bank,clauses,z,collect=None):
    # Independent set-incidence verifier; reason IDs are original clauses or
    # local meet events. No learned clause is trusted beyond its input provenance.
    S=list(map(set,C));P=[{j for j,c in enumerate(S) if r in c} for r in range(n)];E=z['events'];tr=z['trace'];cursor=0;seen=set();T=dict(nodes=0,events=0,meets=0,forces=0,deletions=0,guards=0,open=0)
    def go(i,U,A,Y,parent,choice):
        nonlocal cursor
        assert i not in seen and 0<=i<len(tr);seen.add(i);a=tr[i];T['nodes']+=1;assert a['parent']==parent and a['choice']==choice and a['first']==cursor;assert all(S[j]<=U for j in A);derived={};stop=False
        def domain(rs):
            assert len(rs)==1;d=A.copy()
            for k in rs:
                if k<0:assert k in derived;d&=derived[k][0]
                else:
                    g,p=clauses[k];assert set(ids(g))<=set(Y) and not set(ids(p))&set(Y);d&=set(ids(p))
            return d
        while cursor<a['end']:
            assert not stop;e=E[cursor];cursor+=1;T['events']+=1;k=e['kind']
            if k=='unit':j=e['j'];assert e['row'] in U and P[e['row']]&A=={j}
            elif k=='force':j=e['j'];assert domain(e['reason'])=={j}
            elif k=='meet':
                d=domain(e['left']);q=domain(e['right']);assert all(j==h or S[j]&S[h] for j in d for h in q);v=d&q;assert v==set(e['domain'])
                def global_reason(k):
                    if k<0:return derived[k][1:]
                    g,p=clauses[k];return set(ids(g)),set(ids(p))
                g1,p1=global_reason(e['left'][0]);g2,p2=global_reason(e['right'][0]);g=g1|g2;p=((p1|p2)-A)|v
                assert g<=set(Y) and not p&set(Y) and p&A==v
                derived[-cursor]=(v,g,p)
                if collect is not None:collect.append(dict(event=cursor-1,guard=sorted(g),positive=sorted(p),left=e['left'],right=e['right'],leftDomain=sorted(d),rightDomain=sorted(q)))
                T['meets']+=1;stop=not v;continue
            elif k=='empty':assert not domain(e['reason']);stop=True;continue
            elif k=='delete':
                d=domain(e['reason']);bad=set(e['removed']);assert d and bad and bad<=A-d and all(S[j]&S[h] for j in bad for h in d);A-=bad;T['deletions']+=len(bad);derived.clear();continue
            elif k=='guard-delete':
                bad=set()
                for j,h in e['reasons']:
                    assert j in A-bad;g,p=clauses[h];assert set(ids(g))=={j};p=set(ids(p));assert not p&set(Y) and all(k!=j and S[k]&S[j] for k in p&A);bad.add(j)
                A-=bad;T['guards']+=len(bad);derived.clear();continue
            else:raise AssertionError(k)
            assert S[j]<=U and j in A;Y=Y+[j];U-=S[j];A={h for h in A if not S[h]&S[j]};T['forces']+=1;derived.clear()
        status=a['status'];W=None
        if 'pivot' in a:
            assert not stop;r=a['pivot'];assert r in U;D=P[r]&A;visited=set();last=None
            if 'demandPivot' in a:D=domain(a['demandPivot']);assert D
            for k in a['children']:
                j=tr[k]['choice'];assert j in D-visited and last not in ('WITNESS','UNKNOWN');earlier=visited if 'demandPivot' in a else set();last,W=go(k,U-S[j],{h for h in A-earlier if not S[h]&S[j]},Y+[j],i,j);visited.add(j)
            if status=='REFUSED':assert visited==D and last=='REFUSED'
            elif status=='WITNESS':assert last=='WITNESS'
            else:assert status=='UNKNOWN' and last!='WITNESS' and (last=='UNKNOWN' or visited!=D)
        else:
            assert not a['children']
            if status=='REFUSED':assert stop or ('emptyRow' in a and a['emptyRow'] in U and not P[a['emptyRow']]&A)
            elif status=='WITNESS':assert not U and not stop;W=Y
            else:assert status=='UNKNOWN' and not stop
        T['open']+=status=='UNKNOWN';return status,W
    U=set(range(n));A=set(bank);Y=[]
    for j in z['pins']:assert j in A and S[j]<=U;Y.append(j);U-=S[j];A={k for k in A if not S[k]&S[j]}
    if tr:assert go(0,U,A,Y,-1,-1)==(z['status'],z['witness'])
    else:assert z['status']=='UNKNOWN' and z['witness'] is None
    assert cursor==len(E) and len(seen)==len(tr);return T

def controls():
    rng=random.Random(1597369);T=dict(sources=0,subsets=0,comparisons=0,zeroCaps=0,meets=0,deletions=0,guards=0)
    for _ in range(250):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];B={j for j in range(len(C)) if rng.randrange(5)};full=[]
        for b in range(1<<len(C)):
            T['subsets']+=1;W=list(ids(b))
            if sorted(r for j in W for r in C[j])==list(range(n)):full.append(set(W))
        E=inventory(C,n,[],[])
        for _ in range(8):
            j=rng.randrange(len(C));p={k for k in range(len(C)) if rng.randrange(2)}
            if all(j not in w or w&p for w in full):E.append((1<<j,bits(p)))
        for mode in ('base','unit','meet','indexed','demand'):
            z=solve(C,n,B,E,mode=mode,cap=10000,seconds=3);assert z['status']==('WITNESS' if any(w<=B for w in full) else 'REFUSED');learned=[];v=replay(C,n,B,E,z,learned);T['comparisons']+=1
            for q in learned:
                assert all(not set(q['guard'])<=w or set(q['positive'])&w for w in full)
            for k in ('meets','deletions','guards'):T[k]+=v[k]
            assert solve(C,n,B,E,mode=mode,cap=0)['status']=='UNKNOWN';T['zeroCaps']+=1
        T['sources']+=1
    return T

def actual():
    C=json.loads((P/'columns.json').read_text());old=json.loads((P/'selected_proofs.json').read_text())['clauses'];X=json.loads((P/'incumbent.json').read_text());d=json.loads((P/'conditioned.json').read_text());logs=[json.loads((P/(tag+'-transport-10k.json')).read_text()) for tag in ('full','conditioned')];h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593
    for tag,z,B in zip(('full','conditioned'),logs,(range(len(C)),d['bank'])):replay_star(C,192,B,z,old)
    return C,X,d,inventory(C,192,old,logs)
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
    C,X,d,E=actual();mode,tag=sys.argv[1:3];B=d['bank'] if tag=='conditioned' else range(len(C));pins=d['pins'] if tag=='conditioned' else []
    z=solve(C,192,B,E,pins,X,mode,int(sys.argv[3]),float(sys.argv[4]));z['replay']=replay(C,192,B,E,z);print(json.dumps(z))
