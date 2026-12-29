"""Demand-first original boundary acquisition. No complete interface table.
Classical logic-based Benders/constraint generation; only replayed local
refusals produce cuts. Solver UNSAT without proof remains unverified.
"""
import collections,itertools,json,random,sys,time
from pathlib import Path
from check_pnp_bidi_row_interface_20261215 import bits,ids,chart,basis,remainder
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT
P=Path(__file__).resolve().parent

def local(C,L,required,forbidden,cap=10000):
    # A row outside required and forbidden is optional, not forbidden.
    M={j:bits(C[j]) for j in L};post={r:[j for j in L if r in C[j]] for r in ids(required)};proof=[];memo={};nodes=0;checks=0
    def go(paid):
        nonlocal nodes,checks
        U=required&~paid
        if not U:return 'WITNESS',[]
        if paid in memo:return 'REFUSED',memo[paid]
        if nodes>=cap:return 'UNKNOWN',None
        nodes+=1
        def live(r):
            nonlocal checks
            checks+=len(post[r]);return [j for j in post[r] if not M[j]&(paid|forbidden)]
        r=min(ids(U),key=lambda r:len(live(r)));children=[];block=0;need=1<<r
        for j in post[r]:
            checks+=1
            if M[j]&paid:continue
            if M[j]&forbidden:block|=(M[j]&forbidden)&-(M[j]&forbidden);continue
            s,w=go(paid|M[j])
            if s=='WITNESS':return s,[j]+w
            if s=='UNKNOWN':return s,None
            children.append([j,w]);need|=proof[w]['need'];block|=proof[w]['block']
        k=len(proof);proof.append(dict(paid=paid,row=r,children=children,need=need,block=block));memo[paid]=k
        return 'REFUSED',k
    status,w=go(0)
    return dict(status=status,result=w,proof=proof,nodes=nodes,checks=checks)

def verify_local(C,L,required,forbidden,z):
    # Independent set recurrence, with the *reduced* requirements at each
    # node. Replayed proofs cover all optional completions of the region.
    S={j:set(C[j]) for j in L};Q=set(ids(required));F=set(ids(forbidden));out=[];checks=0
    for e in z['proof']:
        paid=set(ids(e['paid']));r=e['row'];need=set(ids(e['need']));block=set(ids(e['block']));assert need<=Q and block<=F and r in need-paid
        children=dict(e['children']);assert len(children)==len(e['children']);expected=set()
        for j,c in S.items():
            if r not in c:continue
            checks+=1
            if c&paid or c&block:continue
            expected.add(j);assert j in children and 0<=children[j]<len(out)
            p,n,b=out[children[j]];assert p==paid|c and n<=need and b<=block
        assert expected==set(children);out.append((paid,need,block))
    if z['status']=='REFUSED':
        assert 0<=z['result']<len(out);p,n,b=out[z['result']];assert not p;return bits(n),bits(b),checks
    if z['status']=='WITNESS':
        w=z['result'];assert len(w)==len(set(w)) and set(w)<=set(L);pay=set()
        for j in w:assert not pay&S[j];pay|=S[j]
        assert Q<=pay and not pay&F
    else:assert z['status']=='UNKNOWN' and z['result'] is None
    return None,None,checks

def parity_rows(M,L,P0,F):
    D=basis(M[j] for j in L);R=list(ids(F));rhs=remainder(P0|F,D);cols=[remainder(1<<r,D) for r in R];out=[]
    for k in ids(rhs|bits(k for v in cols for k in ids(v))):
        a=[r for r,v in zip(R,cols) if v>>k&1];out.append((a,bool(rhs>>k&1)))
    return out

def solve(C,n,bank,pins,cut,mode='signed',limit=10000000,seconds=8,localcap=20000,queries=200,policy='greedy'):
    start=time.monotonic();M,U,A,o,K,F=chart(C,n,bank,pins,policy);cut=min(cut,len(o));P0=bits(o[:cut]);F=F[cut];L=[j for g in K[:cut] for j in g];R=[j for g in K[cut:] for j in g];assert not any(M[j]&P0 for j in R)
    rows=list(ids(F));ix={j:i for i,j in enumerate(R)};bi={r:len(R)+i for i,r in enumerate(rows)};v=len(R)+len(rows);par=parity_rows(M,L,P0,F) if mode in ('point','signed','affine-factor') else [];aux=sum(max(0,len(a)-2) for a,b in par);s=SAT(v+aux);nextvar=v;events=[];clock=0;status='UNKNOWN';W=None;reason='query cap';counts=collections.Counter();seen=set()
    def add(c):s.add(c);counts['literals']+=len(c)
    def inv(a):return a[0],not a[1]
    def xor(a,b,c):
        add([inv(a),inv(b),inv(c)]);add([a,b,inv(c)]);add([a,inv(b),c]);add([inv(a),b,c])
    for r in o[cut:]:
        p=[ix[j] for j in R if r in C[j]]
        for j,k in itertools.combinations(p,2):add([(j,False),(k,False)])
        if r in bi:
            add([(bi[r],False)]+[(j,True) for j in p])
            for j in p:add([(j,False),(bi[r],True)])
        else:add([(j,True) for j in p])
    for a,b in par:
        p=[(bi[r],True) for r in a]
        if not p:
            if b:add([])
        elif len(p)==1:add([(p[0][0],b)])
        else:
            q=p[0]
            for x in p[1:-1]:
                y=(nextvar,True);nextvar+=1;xor(q,x,y);q=y
            x=p[-1];add([inv(q),(x[0],not b)]);add([q,(x[0],b)])
    assert nextvar==v+aux
    # Gate interning uses original boundary literals; no new free choices.
    gates={};sort=s.api['mk_bool_sort'](s.c)
    def newvar():
        i=len(s.x);x=s.api['mk_const'](s.c,s.sym(s.c,f'x{i}'.encode()),sort);s.x.append(x);s.nx.append(s.api['mk_not'](s.c,x));return (i,True)
    def gate(lits,conj):
        q=tuple(sorted(set(lits)));key=(conj,q)
        if len(q)==1:return q[0]
        if key in gates:return gates[key]
        y=newvar();gates[key]=y
        if conj:
            for x in q:add([inv(y),x])
            add([y]+[inv(x) for x in q])
        else:
            for x in q:add([inv(x),y])
            add([inv(y)]+list(q))
        return y
    def blocked(j):return gate([(bi[r],True) for r in ids(M[j]&F)],False)
    def needlit(r):return [(bi[r],False)] if r in bi else []
    if mode in ('support','factor','affine-factor'):
        # For each locally required row at least one left column is not
        # blocked by a right-side payment. This is necessary, not sufficient.
        for r in ids(P0|F):add(([(bi[r],True)] if r in bi else [])+[inv(blocked(j)) for j in L if r in C[j]])
    initial=s.count
    try:
        for it in range(queries):
            if clock>=limit or time.monotonic()-start>=seconds:reason='outer cap';break
            res,model,clock,_,reason=s.check(limit-clock,max(1,int(1000*(seconds-(time.monotonic()-start)))));counts['masterCalls']+=1
            if res!=1:status='UNSAT_UNVERIFIED' if res==-1 else 'UNKNOWN';break
            model=set(model);rw=[j for j in R if ix[j] in model];pay=0
            for j in rw:assert not pay&M[j];pay|=M[j]
            b=pay&F;assert b==bits(r for r in rows if bi[r] in model);assert (U&~(P0|F))&~pay==0;assert b not in seen;seen.add(b)
            required=P0|(F&~b);forbidden=b
            if mode in ('point','signed','affine-factor'):assert not remainder(required,basis(M[j] for j in L))
            z=local(C,L,required,forbidden,localcap);need,block,checks=verify_local(C,L,required,forbidden,z);counts['localNodes']+=z['nodes'];counts['localChecks']+=z['checks'];counts['replayChecks']+=checks;counts['proofNodes']+=len(z['proof']);e=dict(right=rw,mask=b,local=z);events.append(e)
            if z['status']=='WITNESS':
                W=sorted(list(pins)+rw+z['result']);assert sorted(r for j in W for r in C[j])==list(range(n));status='WITNESS';break
            if z['status']=='UNKNOWN':reason='local cap';break
            # If all needed rows are still unpaid by R and all blockers
            # still paid by R, the local proof excludes the whole cylinder.
            pos=need&F;neg=block
            if mode=='point':pos=F&~b;neg=b
            assert not pos&b and neg&b==neg and not (pos|neg)&~F
            before=s.count
            if mode in ('factor','affine-factor'):
                # Refusal node is true if its pivot is still required and
                # every originally compatible payer is blocked or refuted.
                # A missing child was blocked in the original query, hence
                # must remain blocked. Extra optional rows do not invalidate.
                labels=[]
                for p in z['proof']:
                    children=dict(p['children']);q=needlit(p['row'])
                    for j in L:
                        if p['row'] not in C[j] or M[j]&p['paid']:continue
                        b0=blocked(j);q.append(gate([b0,labels[children[j]]],False) if j in children else b0)
                    labels.append(gate(q,True))
                add([inv(labels[z['result']])]);e['factor']=True
            else:add([(bi[r],True) for r in ids(pos)]+[(bi[r],False) for r in ids(neg)])
            e['cut']=[pos,neg];counts['cuts']+=1;counts['cutLiterals']+=(pos|neg).bit_count();counts['savedLiterals']+=F.bit_count()-(pos|neg).bit_count();counts['learnedClauses']+=s.count-before
    finally:s.close()
    return dict(mode=mode,status=status,witness=W,reason=reason,cut=cut,pins=list(pins),bank=list(bank),policy=policy,left=L,right=R,past=P0,boundary=F,events=events,T=dict(counts),initialClauses=initial,finalClauses=s.count,parityRows=len(par),vars=len(s.x),gates=len(gates),rlimit=clock,seconds=time.monotonic()-start)

def replay(C,n,z):
    M,U,A,o,K,F=chart(C,n,z['bank'],z['pins'],z['policy']);t=z['cut'];L=[j for g in K[:t] for j in g];R=[j for g in K[t:] for j in g];F=F[t];P0=bits(o[:t]);assert (L,R,F,P0)==(z['left'],z['right'],z['boundary'],z['past']);cuts=[];factors=[];checks=0;last=None
    def factor_value(proof,root,b):
        val=[]
        for p in proof:
            children=dict(p['children']);q=not (b>>p['row']&1)
            for j in L:
                if p['row'] in C[j] and not M[j]&p['paid']:
                    q=q and (bool(M[j]&b) or (j in children and val[children[j]]))
            val.append(q)
        return val[root]
    for e in z['events']:
        assert last in (None,'REFUSED');pay=0
        for j in e['right']:assert j in R and not pay&M[j];pay|=M[j]
        b=pay&F;assert b==e['mask'] and not (U&~(P0|F))&~pay;assert all(p&b or q&~b for p,q in cuts);assert all(not factor_value(p,i,b) for p,i in factors)
        if z['mode'] in ('point','signed','affine-factor'):assert not remainder(P0|(F&~b),basis(M[j] for j in L))
        a,q,k=verify_local(C,L,P0|(F&~b),b,e['local']);checks+=k;last=e['local']['status']
        if last=='REFUSED':
            p,h=e['cut'];assert (p,h)==((F&~b,b) if z['mode']=='point' else (a&F,q));cuts.append((p,h))
            if z['mode'] in ('factor','affine-factor'):
                assert e['factor'] and factor_value(e['local']['proof'],e['local']['result'],b);factors.append((e['local']['proof'],e['local']['result']))
    if z['status']=='WITNESS':assert last=='WITNESS' and sorted(z['pins']+z['events'][-1]['right']+z['events'][-1]['local']['result'])==z['witness'];assert sorted(r for j in z['witness'] for r in C[j])==list(range(n))
    else:assert z['status'] in ('UNKNOWN','UNSAT_UNVERIFIED') and z['witness'] is None
    return dict(cuts=len(cuts),checks=checks)

def controls():
    rng=random.Random(3692026);T=collections.Counter()
    for _ in range(120):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];B=[j for j in range(len(C)) if rng.randrange(5)];full=[]
        for a in range(1<<len(B)):
            w=[B[i] for i in ids(a)];T['subsets']+=1
            if sorted(r for j in w for r in C[j])==list(range(n)):full.append(w)
        cut=rng.randrange(n+1)
        for mode in ('noaffine','point','signed','support','factor','affine-factor'):
            z=solve(C,n,B,[],cut,mode,1000000,2,10000,1000);v=replay(C,n,z);assert z['status']==('WITNESS' if full else 'UNSAT_UNVERIFIED'),z;T['comparisons']+=1;T.update(v);T.update(z['T']);T[z['status']]+=1
            for e in z['events']:
                if 'cut' not in e:continue
                p,q=e['cut']
                for w in full:
                    b=bits(r for j in w if j in z['right'] for r in C[j])&z['boundary'];assert p&b or q&~b;T['globalImplications']+=1
        T['sources']+=1
    # Direct partial row requirements: exhaustive all 3^n statuses for six rows
    C=[list(c) for c in itertools.combinations(range(6),3)];L=list(range(len(C)));packs=[0]+[bits(c) for c in C]+[63]
    for values in itertools.product(range(3),repeat=6):
        a=bits(i for i,v in enumerate(values) if v==1);b=bits(i for i,v in enumerate(values) if v==2);z=local(C,L,a,b,10000);p,q,k=verify_local(C,L,a,b,z);ok=any(a&m==a and not b&m for m in packs);assert (z['status']=='WITNESS')==ok
        if not ok:assert not any(p&m==p and not q&m for m in packs)
        T['partialControls']+=1
    return dict(T)
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
    C=json.loads((P/'columns.json').read_text());d=json.loads((P/'conditioned.json').read_text());tag,mode=sys.argv[1:3];B=d['bank'] if tag=='conditioned' else list(range(len(C)));Y=d['pins'] if tag=='conditioned' else [];z=solve(C,192,B,Y,int(sys.argv[3]),mode,10000000,float(sys.argv[4]));z['replay']=replay(C,192,z);(P/f'{tag}-{mode}-{sys.argv[3]}.json').write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k not in ('events','bank','left','right','pins')}))
