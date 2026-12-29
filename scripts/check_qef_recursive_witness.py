#!/usr/bin/env python3
"""DASHI selected recursive relay laboratory; not DuPont's unbound QEF evaluator.
Sources: QEFGCPEDSourceAtlasExact, ProceduralRelayExact, PerfHistory.agda,
FRACDASHNumericInterpreterTargetExact, SignedSSPFRACTRANWeaveExact.
Johl Brown/DASHI extension; DuPont relay, Redding converse, TritWise numerical
contribution kept distinct. Classical ordered FRACTRAN: J. H. Conway (1987).
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sys
from check_qef_situated_composition import merge_inherited

PRIMES = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
PROGRAM = [[47,2],[59,3],[71,5]]
POLICY = 'DASHI-selected-finite-relay-v1'
SOURCE = 'https://github.com/chboishabba/dashi_agda/blob/1d06aadd9ddba8224d01089bd88d1cb37424d4d8/DASHI/Reasoning/QEFGCPEDSourceAtlasExact.agda'

def require(ok, reason):
    if not ok: raise ValueError(reason)

def digest(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()).hexdigest()

def lanes(n):
    require(type(n) is int and n>0,'positive integer carrier')
    v=[]
    for p in PRIMES:
        k=0
        while n%p==0: n//=p;k+=1
        v.append(k)
    return v,n

def phase(n):
    return sum(lanes(n)[0][:3])%3

def wave(states):
    phases=[phase(n) for n in states]
    hist=[phases.count(i) for i in range(3)]
    arrivals=[phases[1:].count(i) for i in range(3)]
    def char(h): return [h[0]-h[2],h[1]-h[2]]
    return {'ordered_phase':phases,'visit_population':hist,'visit_mass':len(states),
            'visit_character':char(hist),'arrival_population':arrivals,
            'arrival_mass':len(states)-1,'arrival_character':char(arrivals)}

def first(n,program):
    for j,(a,b) in enumerate(program):
        q,r=divmod(n*a,b)
        if r==0:return j,q
    return None

def converse(y,program):
    out=[]
    for j,(a,b) in enumerate(program):
        x=Fraction(y*b,a)
        if x.denominator==1 and x>0 and first(x.numerator,program)==(j,y):
            out.append([j,x.numerator])
    return out

def invitation(name,seed,program,expected,requires=()):
    return {'name':name,'seed':seed,'program':program,'encoded':expected,'policy':POLICY,
            'requires':sorted(requires)}

def produce(inv,parents,next_inv,facts):
    n=inv['seed'];steps=[];states=[n]
    for _ in range(128):
        s=first(n,inv['program'])
        if s is None:break
        j,y=s;v,r=lanes(n);w,t=lanes(y)
        steps.append({'before':n,'rule':j,'after':y,'lane_delta':[b-a for a,b in zip(v,w)],'cofactor':[r,t]})
        n=y;states.append(n)
    else:raise ValueError('resource cap; not a proof of rejection')
    return {'invitation':inv,'parents':sorted(parents),'next':next_inv,'facts':facts,
            'steps':steps,'result':n,'wave':wave(states),'source':SOURCE}

def verify(body,store,root):
    """Independent arithmetic path: Fraction, not producer's divmod stepper.
    Caller supplies only previously accepted parent bodies and trusted root.
    No claim of external verifier identity or cryptographic authorization.
    """
    inv=body['invitation'];program=inv['program'];n=inv['seed']
    require(inv['policy']==POLICY and type(n) is int and n>0,'invitation policy')
    require(all(type(a) is int and type(b) is int and a>0 and b>0 for a,b in program),'positive FRACTRAN rules')
    ps=body['parents'];require(ps==sorted(set(ps)),'unique canonical parent IDs')
    require(body['source']==SOURCE,'source locator')
    if not ps:
        require(inv==root,'trusted root invitation')
        require(body['facts']=={'source:original-seed':root['seed']},'trusted root fact')
    for p in ps:
        require(p in store and digest(store[p])==p,'unavailable or mismatched parent')
        parent=store[p]
        require(inv in parent['next'] and n==parent['result'],'actual next invitation seam')
        for k,v in parent['facts'].items():require(k in body['facts'] and body['facts'][k]==v,'protected shared source conflict: '+k)
    require(sorted(store[p]['invitation']['name'] for p in ps)==inv['requires'],'complete designated parent inventory')
    # This selected arithmetic fixture admits no fresh protected facts.
    # New evidence belongs to a separately authorized extension, not this union.
    if ps:
        require(body['facts']==merge_inherited(store[p]['facts'] for p in ps),
                'invented inherited source fact')
    require(len(body['steps'])<=128,'bounded receipt')
    states=[n]
    for row in body['steps']:
        # Evaluate all rules independently and select the earliest integer result.
        values=[Fraction(n*a,b) for a,b in program]
        choices=[i for i,v in enumerate(values) if v.denominator==1]
        require(bool(choices),'step after terminal')
        j=choices[0];y=values[j].numerator
        require((row['before'],row['rule'],row['after'])==(n,j,y),'ordered rule receipt')
        v,r=lanes(n);w,t=lanes(y)
        require(row['lane_delta']==[b-a for a,b in zip(v,w)] and row['cofactor']==[r,t],'signed SSP receipt')
        n=y;states.append(n)
    require(all(Fraction(n*a,b).denominator!=1 for a,b in program),'not terminal')
    require(n==body['result']==inv['encoded'],'selected evaluation/declared encoding mismatch')
    # Independently reconstruct the character using the basis 1,zeta.
    ph=[]
    for state in states:
        v=0
        for p in (2,3,5):
            while state%p==0:state//=p;v+=1
        ph.append(v%3)
    basis=((1,0),(0,1),(-1,-1))
    def observe(q):return [sum(basis[i][j] for i in q) for j in (0,1)]
    h=body['wave']
    require(h=={'ordered_phase':ph,'visit_population':[ph.count(i) for i in range(3)],
                'visit_mass':len(ph),'visit_character':observe(ph),'arrival_population':[ph[1:].count(i) for i in range(3)],
                'arrival_mass':len(ph)-1,'arrival_character':observe(ph[1:])},'wave observation mismatch')
    require(all(q['seed']==n and q['policy']==POLICY for q in body['next']),'next invitation source')
    return True

def accept(body,store,root):
    verify(body,store,root);key=digest(body);store[key]=deepcopy(body);return key

def build():
    root=invitation('Original three-step witness',30,PROGRAM,196883)
    left=invitation('Converse A: reverse order',196883,[[5,71],[3,59],[2,47]],30,[root['name']])
    right=invitation('Converse B: different order',196883,[[2,47],[3,59],[5,71]],30,[root['name']])
    join=invitation('Collective next invitation',30,PROGRAM,196883,[left['name'],right['name']])
    facts={'source:original-seed':30};store={}
    a=accept(produce(root,[],[left,right],facts),store,root)
    b=accept(produce(left,[a],[join],facts),store,root)
    c=accept(produce(right,[a],[join],facts),store,root)
    d=accept(produce(join,[b,c],[],facts),store,root)
    return root,store,[a,b,c,d]

def verify_bundle(result,root):
    require(result['root']==root and result['scope']==POLICY,'trusted bundle policy')
    require(result['qef_original_slots']==['unbound']*8 and result['qef_original_evaluator']=='unbound','unbound source firewall')
    pending=result['witnesses'];accepted={};order=result['order']
    require(len(order)==len(set(order)) and set(order)==set(pending),'complete unique inventory')
    for key in order:
        body=pending[key];require(digest(body)==key,'content digest mismatch')
        accept(body,accepted,root)
    return accepted

def tests(root,store,ids):
    a,b,c,d=ids;checks=Counter()
    def ok(name,v):require(v,name);checks[name]+=1
    def reject(name,body,parents=store):
        try:verify(body,parents,root)
        except ValueError:checks[name]+=1;return
        raise AssertionError('accepted invalid '+name)
    ok('original trace',[r['after'] for r in store[a]['steps']]==[705,13865,196883])
    ok('complete converse',converse(196883,PROGRAM)==[[0,8378],[1,10011],[2,13865]])
    ok('distinct actual histories',store[b]['steps']!=store[c]['steps'] and store[b]['result']==store[c]['result']==30)
    ok('arrival cancellation',store[a]['wave']['arrival_character']==[0,0] and store[a]['wave']['arrival_mass']==3)
    ok('shared ancestry counted once',len(store)==4 and set(store[d]['parents'])=={b,c} and store[b]['parents']==store[c]['parents']==[a])
    for y in range(1,3001):
        ref=[]
        for j,(p,q) in enumerate(PROGRAM):
            if y*q%p==0:
                x=y*q//p;vals=[Fraction(x*u,v) for u,v in PROGRAM];valid=[i for i,w in enumerate(vals) if w.denominator==1]
                if valid and valid[0]==j and vals[j]==y:ref.append([j,x])
        ok('inverse fibre',converse(y,PROGRAM)==ref)
    for key in ids:
        body=store[key];ok('independent replay',verify(body,store,root));ok('content identity',digest(body)==key)
        for i,row in enumerate(body['steps']):
            for f in ('before','after','rule'):
                x=deepcopy(body);x['steps'][i][f]+=1;reject('tampered arithmetic receipt',x)
            x=deepcopy(body);x['steps'][i]['lane_delta'][0]+=1;reject('tampered SSP receipt',x)
        x=deepcopy(body);x['wave']['visit_mass']+=1;reject('tampered zero mode',x)
        x=deepcopy(body);x['invitation']['encoded']+=1;reject('tampered encoding',x)
        if body['parents']:
            x=deepcopy(body);x['facts']['source:original-seed']=31;reject('protected source conflict',x)
            x=deepcopy(body);x['parents']=['missing'];reject('unavailable dependency',x)
    x=deepcopy(store[d]);x['parents']=[a];reject('wrong next invitation',x)
    x=deepcopy(store[d]);x['parents']=[b];reject('omitted required branch',x)
    x=deepcopy(store[d]);x['facts']['source:invented']=1;reject('fabricated inherited row',x)
    x=deepcopy(store[a]);x['facts']['source:original-seed']=31;reject('changed root fact',x)
    x=deepcopy(store[a]);x['steps']=x['steps'][:2];reject('incomplete synthesis',x)
    # Complete branch histories have the same wave population, but different receipts.
    ok('wave not history',store[b]['wave']==store[c]['wave'] and digest(store[b])!=digest(store[c]))
    # A self-evaluation/encoding match never implies the missing original predicates.
    return dict(checks)

if __name__=='__main__':
    root,store,ids=build();checks=tests(root,store,ids)
    result={'scope':POLICY,'qef_original_slots':['unbound']*8,'qef_original_evaluator':'unbound',
            'root':root,'order':ids,'witnesses':store,'converse':converse(196883,PROGRAM),'tests':checks,
            'authority':'local finite reference replay only; no external publication, ZKP or proof-kernel acceptance'}
    require(verify_bundle(json.loads(json.dumps(result)),root)==store,'bundle roundtrip')
    checks['exported bundle replay']=1
    bad=deepcopy(result);bad['order'][0],bad['order'][-1]=bad['order'][-1],bad['order'][0]
    try:verify_bundle(bad,root)
    except ValueError:checks['out of order bundle rejection']=1
    else:raise AssertionError('accepted broken bundle order')
    if len(sys.argv)>1:Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
    print('PASS',sum(checks.values()),checks)
