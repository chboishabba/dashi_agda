# DASHI / Johl Brown, ChatGPT-assisted. Original-row parity explanations.
# A scoped normal lifts to a global signed escape clause, then reuse in DFS.
import json,sys,time,random
from pathlib import Path
from check_pnp_bidi_star_projection_20261215 import contract,verify,bits,ids
P=Path(__file__).resolve().parent

def lift(C,U,A,e):
    M=[bits(c) for c in C];allc=(1<<len(C))-1
    def escape(a,J):
        N=bits(a['normal']);assert N&~U==0
        R=0
        for j in ids(J):R|=M[j]
        return bits(j for j in ids(allc&~A) if not M[j]&R and (M[j]&N).bit_count()%2)
    if e['kind']=='parity':return 0,escape(e,0)
    j=e['j'];neg=1<<j
    if e['kind']=='star':return neg,escape(e,neg)
    r=e['row'];pos=bits(k for k in ids(allc&~A) if r in C[k] and not M[k]&M[j])
    for a in e['reasons']:
        if not a.get('overlap'):pos|=escape(a,neg|1<<a['k'])
    return neg,pos

def solve(C,n,bank,pins=(),priority=(),demands=(),mode='transport',cap=1000,seconds=20):
    start=time.monotonic();M=[bits(c) for c in C];post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[post[a]|post[b]|post[c] for a,b,c in C];prio=set(priority)
    # Retain only unique clauses. Old demands have supplied provenance.
    clauses=list(dict.fromkeys((0,bits(e)) for e in demands));known=set(clauses);events=[];trace=[];bankmask=bits(bank);buckets={};activeIndex=0
    T=dict(nodes=0,forced=0,globalScans=0,globalDeletes=0,globalForces=0,globalRefusals=0,starCalls=0,starDeleted=0,pairDeleted=0,globalXors=0,readbackXors=0,projectionXors=0,forms=0,starTests=0,pairTests=0,learned=0,learnedLiterals=0,bestDepth=0,indexChecks=0,indexDominated=0,indexRetired=0,indexPeak=0,indexVisits=0)
    def register(i):
        nonlocal activeIndex
        neg,pos=clauses[i];pos&=bankmask
        if neg&~bankmask:return
        L=buckets.get(neg,[]);keep=[]
        for q,k in L:
            T['indexChecks']+=1
            if q&~pos==0:T['indexDominated']+=1;return
            if pos&~q:keep.append((q,k))
        T['indexRetired']+=len(L)-len(keep);activeIndex+=1+len(keep)-len(L);T['indexPeak']=max(T['indexPeak'],activeIndex);buckets[neg]=keep+[(pos,i)]
    def eligible(mask):
        a=[i for _,i in buckets.get(0,())]
        for j in ids(mask):
            T['indexVisits']+=1;a.extend(i for _,i in buckets.get(1<<j,()))
        return sorted(a)
    if mode=='indexed':
        for i in range(len(clauses)):register(i)
    def go(U,A,Y,parent=-1,choice=-1):
        if T['nodes']>=cap or time.monotonic()-start>=seconds:return 'UNKNOWN',None
        index=len(trace);rec=dict(parent=parent,choice=choice,first=len(events),children=[]);trace.append(rec);T['nodes']+=1
        def end(status,W=None):rec['status']=status;rec.setdefault('end',len(events));return status,W
        while U:
            T['bestDepth']=max(T['bestDepth'],len(Y))
            if time.monotonic()-start>=seconds:return end('UNKNOWN')
            L,r=min(((post[r]&A,r) for r in ids(U)),key=lambda v:(v[0].bit_count(),v[1]))
            if not L:rec['emptyRow']=r;return end('REFUSED')
            if L.bit_count()==1:
                j=L.bit_length()-1;events.append(dict(kind='unit',j=j,row=r));U^=M[j];A&=~conf[j];Y=Y+[j];T['forced']+=1;continue
            selected=bits(Y);changed=False
            if mode in ('transport','indexed'):
                for i in eligible(A|selected) if mode=='indexed' else range(len(clauses)):
                    neg,pos=clauses[i]
                    T['globalScans']+=1
                    if neg&~(A|selected) or pos&selected:continue
                    nr=neg&~selected;pr=pos&A
                    if not nr and not pr:
                        events.append(dict(kind='clause-empty',index=i));T['globalRefusals']+=1;return end('REFUSED')
                    if not pr and nr.bit_count()==1:
                        j=nr.bit_length()-1;assert A>>j&1;events.append(dict(kind='clause-delete',index=i,j=j));A&=~nr;T['globalDeletes']+=1;changed=True;break
                    if not nr and pr.bit_count()==1:
                        j=pr.bit_length()-1;events.append(dict(kind='clause-force',index=i,j=j));U^=M[j];A&=~conf[j];Y=Y+[j];T['globalForces']+=1;changed=True;break
                if changed:continue
            if mode=='base':break
            dead,E,t=contract(C,n,U,A,'pair',2,targets=L,source=(M,post));T['starCalls']+=1
            for k,v in t.items():T[k]+=v
            if not dead:break
            learned=[]
            if mode in ('transport','indexed'):
                for e in E:
                    c=lift(C,U,A,e)
                    if c not in known:
                        known.add(c);clauses.append(c);learned.append([list(ids(c[0])),list(ids(c[1]))]);T['learned']+=1;T['learnedLiterals']+=c[0].bit_count()+c[1].bit_count()
                        if mode=='indexed':register(len(clauses)-1)
            events.append(dict(kind='projection',deleted=list(ids(dead)),certificates=E,learned=learned));A&=~dead
        if not U:T['bestDepth']=max(T['bestDepth'],len(Y));return end('WITNESS',Y)
        rec['end']=len(events);rec['pivot']=r
        for j in sorted(ids(L),key=lambda j:(j not in prio,j)):
            k=len(trace);z,W=go(U^M[j],A&~conf[j],Y+[j],index,j)
            if len(trace)>k:rec['children'].append(k)
            if z!='REFUSED':return end(z,W)
        return end('REFUSED')
    U=(1<<n)-1;A=bits(bank)
    for j in pins:assert A>>j&1 and U&M[j]==M[j];U^=M[j];A&=~conf[j]
    status,W=go(U,A,list(pins));return dict(mode=mode,status=status,witness=W,seconds=time.monotonic()-start,cap=cap,pins=list(pins),T=T,events=events,trace=trace)

def replay(C,n,bank,z,demands=()):
    # Independent set replay of chronology and source-global clause transport.
    S=list(map(set,C));R=set(range(n));allc=set(range(len(C)));P=[{j for j,c in enumerate(S) if r in c} for r in R];E=z['events'];tr=z['trace'];clauses=list(dict.fromkeys((frozenset(),frozenset(e)) for e in demands));known=set(clauses);cursor=0;used=set();T=dict(nodes=0,events=0,normalChecks=0,learned=0,reuses=0,open=0)
    def independent_lift(U,A,e):
        def escape(a,J):
            N=set(a['normal']);assert N<=U;return {k for k in allc-A if all(not S[k]&S[j] for j in J) and len(S[k]&N)%2}
        if e['kind']=='parity':return frozenset(),frozenset(escape(e,set()))
        j=e['j'];J={j}
        if e['kind']=='star':return frozenset(J),frozenset(escape(e,J))
        pos={k for k in P[e['row']]-A if not S[k]&S[j]}
        for a in e['reasons']:
            if not a.get('overlap'):pos|=escape(a,J|{a['k']})
        return frozenset(J),frozenset(pos)
    def node(i,U,A,Y,parent,choice):
        nonlocal cursor
        assert i not in used and 0<=i<len(tr);used.add(i);T['nodes']+=1;a=tr[i];assert a['parent']==parent and a['choice']==choice and a['first']==cursor;assert all(S[j]<=U for j in A)
        stop=False
        while cursor<a['end']:
            assert not stop;e=E[cursor];cursor+=1;T['events']+=1;k=e['kind']
            if k=='unit':j=e['j'];assert e['row'] in U and P[e['row']]&A=={j};U-=S[j];A={h for h in A if not S[h]&S[j]};Y=Y+[j]
            elif k=='projection':
                dead=set(e['deleted']);T['normalChecks']+=verify(C,n,bits(U),bits(A),bits(dead),e['certificates']);new=[]
                if z['mode'] in ('transport','indexed'):
                    for cert in e['certificates']:
                        c=independent_lift(U,A,cert)
                        if c not in known:known.add(c);clauses.append(c);new.append([sorted(c[0]),sorted(c[1])]);T['learned']+=1
                assert new==e['learned'];A-=dead
            else:
                neg,pos=clauses[e['index']];assert neg<=A|set(Y) and not pos&set(Y);nr=neg-set(Y);pr=pos&A;T['reuses']+=1
                if k=='clause-empty':assert not nr and not pr;stop=True
                elif k=='clause-delete':assert not pr and nr=={e['j']};A-=nr
                else:
                    j=e['j'];assert k=='clause-force' and not nr and pr=={j};U-=S[j];A={h for h in A if not S[h]&S[j]};Y=Y+[j]
        status=a['status'];children=a['children'];W=None
        if 'pivot' in a:
            assert not stop;r=a['pivot'];assert r in U;D=P[r]&A;seen=set();last=None
            for k in children:
                j=tr[k]['choice'];assert j in D-seen and last not in ('UNKNOWN','WITNESS');seen.add(j);last,W=node(k,U-S[j],{h for h in A if not S[h]&S[j]},Y+[j],i,j)
            if status=='REFUSED':assert seen==D and last=='REFUSED'
            elif status=='WITNESS':assert last=='WITNESS'
            else:assert status=='UNKNOWN' and last!='WITNESS' and (last=='UNKNOWN' or seen!=D)
        else:
            assert not children
            if status=='REFUSED':assert stop or ('emptyRow' in a and a['emptyRow'] in U and not P[a['emptyRow']]&A)
            elif status=='WITNESS':assert not U and not stop;W=Y
            else:assert status=='UNKNOWN' and not stop
        T['open']+=status=='UNKNOWN';return status,W
    U=R.copy();A=set(bank);Y=[]
    for j in z['pins']:assert j in A and S[j]<=U;U-=S[j];A={h for h in A if not S[h]&S[j]};Y.append(j)
    if tr:status,W=node(0,U,A,Y,-1,-1);assert (status,W)==(z['status'],z['witness'])
    else:assert z['status']=='UNKNOWN'
    assert len(used)==len(tr) and cursor==len(E);return T

def test():
    rng=random.Random(1597369);T=dict(sources=0,subsets=0,comparisons=0,learned=0,reuses=0,guardImplications=0)
    for _ in range(300):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];bank={j for j in range(len(C)) if rng.randrange(5)};full=[]
        for b in range(1<<len(C)):
            T['subsets']+=1;W=set(ids(b))
            if sorted(r for j in W for r in C[j])==list(range(n)):full.append(W)
        for mode in ('base','local','transport','indexed'):
            z=solve(C,n,bank,mode=mode,cap=10000,seconds=5);assert z['status']==('WITNESS' if any(W<=bank for W in full) else 'REFUSED');v=replay(C,n,bank,z);T['comparisons']+=1;T['learned']+=v['learned'];T['reuses']+=v['reuses']
            for e in z['events']:
                for neg,pos in e.get('learned',[]):
                    for W in full:assert not set(neg)<=W or set(pos)&W;T['guardImplications']+=1
            assert solve(C,n,bank,mode=mode,cap=0)['status']=='UNKNOWN'
        T['sources']+=1
    return T
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(test()));sys.exit()
    C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());d=json.loads((P/'conditioned.json').read_text());conditioned=sys.argv[2]=='conditioned';B=d['bank'] if conditioned else list(range(len(C)));pins=d['pins'] if conditioned else [];D=json.loads((P/'selected_proofs.json').read_text())['clauses'];mode=sys.argv[1];z=solve(C,192,B,pins,X,D if mode in ('transport','indexed') else (),mode,int(sys.argv[3]),float(sys.argv[4]));z['replay']=replay(C,192,B,z,D if mode in ('transport','indexed') else ());print(json.dumps(z))
