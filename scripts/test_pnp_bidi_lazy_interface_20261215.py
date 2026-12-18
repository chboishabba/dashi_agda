"""Independent finite checks of transported signed and factored refusals."""
import copy,collections,itertools,json,random
from pathlib import Path
from check_pnp_bidi_lazy_interface_20261215 import local,verify_local,solve,replay,bits,ids,controls
P=Path(__file__).resolve().parent

def factor(C,L,proof,root,past,b):
    S={j:set(C[j]) for j in L};val=[]
    for p in proof:
        paid=set(ids(p['paid']));r=p['row'];children=dict(p['children'])
        val.append((r in past or r not in b) and all(bool(s&b) or (j in children and val[children[j]]) for j,s in S.items() if r in s and not s&paid))
    return val[root]

def extra():
    rng=random.Random(3692026);T=collections.Counter();strict=None
    for i in range(200):
        n=rng.choice([6,9]);C=[rng.sample(range(n),3) for _ in range(rng.randrange(1,10))];L=list(range(len(C)));past=set(r for r in range(n) if rng.randrange(3)==0);F=set(range(n))-past;packs=[]
        for a in range(1<<len(C)):
            w=[r for j in ids(a) for r in C[j]];T['subsets']+=1
            if len(w)==len(set(w)):packs.append(set(w))
        for _ in range(4):
            b={r for r in F if rng.randrange(2)};q=past|(F-b);z=local(C,L,bits(q),bits(b));a,k,_=verify_local(C,L,bits(q),bits(b),z);T['queries']+=1
            if z['status']!='REFUSED':continue
            need=set(ids(a))-past;block=set(ids(k));T['refusals']+=1
            for v in range(1<<len(F)):
                b0={r for j,r in enumerate(sorted(F)) if v>>j&1};cylinder=not need&b0 and block<=b0;factored=factor(C,L,z['proof'],z['result'],past,b0);T['factorValuations']+=1
                assert not cylinder or factored
                if factored:assert not any((past|(F-b0))<=p and not p&b0 for p in packs);T['factorRefusals']+=1
                if factored and not cylinder:T['strictExtra']+=1
    # Minimal strict original-row control, all 16 boundary states.
    C=[[0,1,2],[0,3,4]];L=[0,1];P0={0};F={1,2,3,4};z=local(C,L,bits(P0|{2,4}),bits([1,3]));a,k,_=verify_local(C,L,bits(P0|{2,4}),bits([1,3]),z);assert z['status']=='REFUSED';f=0;c=0
    for v in range(16):
        b={r for r in F if v>>(r-1)&1};f+=factor(C,L,z['proof'],z['result'],P0,b);c+=set(ids(k))<=b and not(set(ids(a))-P0)&b
    assert (c,f)==(4,9)
    # Tamper with a proof's blockers so it no longer covers all original payers.
    bad=copy.deepcopy(z);bad['proof'][bad['result']]['block']=0
    try:verify_local(C,L,bits(P0|{2,4}),bits([1,3]),bad)
    except AssertionError:T['mutations']+=1
    else:raise AssertionError('removed blockers accepted')
    bad=copy.deepcopy(z);bad['proof']=[];bad['status']='REFUSED';bad['result']=0
    try:verify_local(C,L,bits(P0|{2,4}),bits([1,3]),bad)
    except AssertionError:T['mutations']+=1
    else:raise AssertionError('open proof promoted')
    return dict(T),dict(C=C,initialMask=[1,3],cylinder=c,factored=f,total=16)

def actual():
    C=json.loads((P/'columns.json').read_text());out=[]
    for p in sorted(P.glob('*-*-*.json')):
        z=json.loads(p.read_text())
        if 'events' not in z:continue
        v=replay(C,192,z);assert v==z['replay'];out.append(dict(file=p.name,mode=z['mode'],status=z['status'],cut=z['cut'],boundary=z['boundary'].bit_count(),left=len(z['left']),right=len(z['right']),T=z['T'],replay=v,rlimit=z['rlimit'],seconds=z['seconds']))
    # Strict actual-source example from a one-node proof, with small relevant support.
    z=json.loads((P/'full-noaffine-24.json').read_text());P0=set(ids(z['past']));F=set(ids(z['boundary']));L=z['left'];examples=[]
    for e in z['events']:
        a=e['local'];p=a['proof'][a['result']]
        if len(a['proof'])!=1:continue
        r=p['row'];S=[(j,sorted(set(C[j])&F)) for j in L if r in C[j]];support=set(x for _,s in S for x in s)|({r} if r in F else set());need,block=map(lambda x:set(ids(x)),e['cut'])
        if len(support)>16 or not support:continue
        total=1<<len(support);f=c=0
        for v in range(total):
            b={r for i,r in enumerate(sorted(support)) if v>>i&1};f+=factor(C,L,a['proof'],a['result'],P0,b);c+=not need&b and block<=b
        if f>c:examples.append(dict(row=r,postings=S,support=sorted(support),need=sorted(need),block=sorted(block),cylinder=c,factored=f,total=total))
    ex=max(examples,key=lambda e:e['factored']/e['total']-e['cylinder']/e['total']);return out,ex
if __name__=='__main__':
    a,b=extra();out,e=actual();r=dict(controls=controls(),extra=a,strict=b,actual=out,actualExample=e);(P/'receipt.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='actual'}));print('actual',len(out),'cuts',sum(x['replay']['cuts'] for x in out),'checks',sum(x['replay']['checks'] for x in out))
