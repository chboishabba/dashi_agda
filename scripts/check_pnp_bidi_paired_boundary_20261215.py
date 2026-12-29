"""Paired partial-interface witness descent; no complete boundary table.
A failed digit can be skipped only by a replayed original-region proof.
"""
import collections,json,random,sys,time
from pathlib import Path
from check_pnp_bidi_lazy_interface_20261215 import local,verify_local,bits,ids,chart
P=Path(__file__).resolve().parent

def run(C,n,bank,pins,cut,priority=(),cap=2000,localcap=1000,seconds=4):
    start=time.monotonic();M,U,A,o,K,F=chart(C,n,bank,pins,'greedy');cut=min(cut,len(o));P0=bits(o[:cut]);F=F[cut];Q0=U&~(P0|F);L=[j for g in K[:cut] for j in g];R=[j for g in K[cut:] for j in g];banks=(L,R);base=(P0,Q0);pref=bits(r for j in priority if j in R for r in C[j]);proof=[];cache=[[],[]];trace=[];T=collections.Counter();best=0
    def payment(w):return bits(r for j in w for r in C[j])
    def visit(a,b,old):
        nonlocal best
        if T['nodes']>=cap or time.monotonic()-start>=seconds:return 'UNKNOWN',None
        i=len(trace);e=dict(a=a,b=b,steps=[],children=[]);trace.append(e);T['nodes']+=1;T['maxFixed']=max(T['maxFixed'],(a|b).bit_count());W=[]
        def end(s,w=None):e['status']=s;return s,w
        for side in (0,1):
            req=base[side]|(a if side==0 else b);ban=b if side==0 else a
            # Cached signed proof conditions on partial rows remain valid.
            hit=next((k for k,need,block in cache[side] if not need&~req and not block&~ban),None)
            if hit is not None:e['steps'].append(dict(side=side,kind='reuse-refusal',proof=hit));T['refusalReuse']+=1;return end('REFUSED')
            w=old[side]
            if w is not None and not req&~payment(w) and not ban&payment(w):e['steps'].append(dict(side=side,kind='reuse-witness',w=w));T['witnessReuse']+=1;W.append(w);continue
            z=local(C,banks[side],req,ban,localcap);need,block,checks=verify_local(C,banks[side],req,ban,z);k=len(proof);proof.append(dict(side=side,req=req,ban=ban,run=z));e['steps'].append(dict(side=side,kind='query',proof=k));T['calls']+=1;T['localNodes']+=z['nodes'];T['localChecks']+=z['checks'];T['replayChecks']+=checks
            if z['status']=='REFUSED':cache[side].append((k,need,block));return end('REFUSED')
            if z['status']=='UNKNOWN':return end('UNKNOWN')
            W.append(z['result'])
        l=payment(W[0]);r=payment(W[1]);bad=F&~(l^r);assert not bad&(a|b);T['bestPaid']=max(T['bestPaid'],(l|r).bit_count());best=max(best,(F&~bad).bit_count())
        if not bad:
            w=sorted(list(pins)+W[0]+W[1]);assert sorted(r for j in w for r in C[j])==list(range(n));return end('WITNESS',w)
        # Conflict is on an unassigned original row. Branch only there.
        row=min(ids(bad),key=lambda r:(sum(r in C[j] for j in A),r));e['pivot']=row;bit=1<<row
        for right in (bool(pref&bit),not bool(pref&bit)):
            k=len(trace);s,w=visit(a if right else a|bit,b|bit if right else b,W)
            if len(trace)>k:e['children'].append([right,k])
            if s!='REFUSED':return end(s,w)
        return end('REFUSED')
    status,w=visit(0,0,[None,None]);return dict(status=status,witness=w,pins=list(pins),bank=list(bank),cut=cut,proof=proof,trace=trace,T=dict(T),bestAgreed=best,boundary=F.bit_count(),seconds=time.monotonic()-start)

def replay(C,n,z):
    M,U,A,o,K,F=chart(C,n,z['bank'],z['pins'],'greedy');t=z['cut'];P0=set(o[:t]);F=set(ids(F[t]));Q0=set(ids(U))-P0-F;S=list(map(set,C));B=[[j for g in K[:t] for j in g],[j for g in K[t:] for j in g]];base=[P0,Q0];proven=[];cursor=0;seen=set();checks=0
    def payment(w):
        pay=set()
        for j in w:assert not pay&S[j];pay|=S[j]
        return pay
    def node(i,a,b):
        nonlocal cursor,checks
        assert i not in seen;seen.add(i);e=z['trace'][i];assert (e['a'],e['b'])==(bits(a),bits(b));assert not a&b and a|b<=F;W=[];last=None
        for side,q in enumerate(e['steps']):
            assert q['side']==side and last not in ('REFUSED','UNKNOWN');req=base[side]|(a if side==0 else b);ban=b if side==0 else a
            if q['kind']=='reuse-refusal':
                h,need,block=proven[q['proof']];assert h==side and need<=req and block<=ban;last='REFUSED'
            elif q['kind']=='reuse-witness':
                w=q['w'];assert set(w)<=set(B[side]);p=payment(w);assert req<=p and not ban&p;W.append(w);last='WITNESS'
            else:
                assert q['kind']=='query' and q['proof']==cursor;p=z['proof'][cursor];cursor+=1;assert (p['side'],p['req'],p['ban'])==(side,bits(req),bits(ban));x,y,k=verify_local(C,B[side],bits(req),bits(ban),p['run']);checks+=k;last=p['run']['status'];proven.append((side,set(ids(x)),set(ids(y))) if last=='REFUSED' else (-1,set(),set()))
                if last=='WITNESS':W.append(p['run']['result'])
        status=e['status'];w=None
        if 'pivot' in e:
            assert len(W)==2;r=e['pivot'];assert r in F-(a|b) and ((r in payment(W[0]))==(r in payment(W[1])));branches=set();last=None
            for right,k in e['children']:
                assert right not in branches and last not in ('UNKNOWN','WITNESS');branches.add(right);last,w=node(k,a if right else a|{r},b|{r} if right else b)
            if status=='REFUSED':assert branches=={True,False} and last=='REFUSED'
            elif status=='WITNESS':assert last=='WITNESS'
            else:assert status=='UNKNOWN' and last!='WITNESS' and (last=='UNKNOWN' or len(branches)<2)
        elif status=='WITNESS':
            assert len(W)==2;w=sorted(z['pins']+W[0]+W[1]);assert sorted(r for j in w for r in C[j])==list(range(n))
        else:assert last==status and status in ('REFUSED','UNKNOWN')
        return status,w
    if z['trace']:assert node(0,set(),set())==(z['status'],z['witness'])
    else:assert z['status']=='UNKNOWN' and z['witness'] is None
    assert cursor==len(z['proof']) and len(seen)==len(z['trace']);return dict(nodes=len(seen),checks=checks,queries=cursor)

def test():
    rng=random.Random(369);T=collections.Counter()
    for _ in range(160):
        n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for _ in range(rng.randrange(1,13))];B=[j for j in range(len(C)) if rng.randrange(5)];W=[]
        for v in range(1<<len(B)):
            w=[B[i] for i in ids(v)];T['subsets']+=1
            if sorted(r for j in w for r in C[j])==list(range(n)):W.append(w)
        pins=rng.sample(W[0],rng.randrange(len(W[0])+1)) if W else [];cut=rng.randrange(n+1);z=run(C,n,B,pins,cut,cap=10000,localcap=10000,seconds=3);v=replay(C,n,z);assert z['status']==('WITNESS' if W else 'REFUSED');T['comparisons']+=1;T[z['status']]+=1;T.update(v);T['witnessReuse']+=z['T'].get('witnessReuse',0);T['refusalReuse']+=z['T'].get('refusalReuse',0)
        a=run(C,n,B,pins,cut,cap=0);replay(C,n,a);assert a['status']=='UNKNOWN';T['zeroCaps']+=1
    return dict(T)
if __name__=='__main__':
    if sys.argv[1]=='test':print(json.dumps(test()));sys.exit()
    C=json.loads((P/'columns.json').read_text());d=json.loads((P/'conditioned.json').read_text());X=json.loads((P/'incumbent.json').read_text());tag=sys.argv[1];B=d['bank'] if tag=='conditioned' else range(len(C));Y=d['pins'] if tag=='conditioned' else [];z=run(C,192,B,Y,int(sys.argv[2]),X,2000,1000,5);z['replay']=replay(C,192,z);(P/f'paired-{tag}-{sys.argv[2]}.json').write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k not in ('proof','trace','bank','pins')}))
