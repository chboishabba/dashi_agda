import json,time,sys
from check_pnp_bidi_collective_implication_20261215 import *

def frontier(src,bank,z,old):
    # Same independently replayed original branch frontier as the existing donor.
    replay_star(src.C,src.n,bank,z,old);assert z['status']=='UNKNOWN'
    E=z['events'];tr=z['trace'];out=[]
    def visit(i,A,Y):
        a=tr[i];assert a['status']=='UNKNOWN'
        for e in E[a['first']:a['end']]:
            k=e['kind']
            if k in ('unit','clause-force'):
                j=e['j'];Y=Y+[j];A&=~src.conf[j]
            elif k=='projection':A&=~bits(e['deleted'])
            elif k=='clause-delete':A&=~(1<<e['j'])
            else:raise AssertionError(k)
        if 'pivot' not in a:out.append(dict(node=i,choice=None,Y=Y,A=list(ids(A))));return
        D=src.post[a['pivot']]&A
        for k in a['children']:
            j=tr[k]['choice'];assert D>>j&1;D&=~(1<<j)
            if tr[k]['status']=='UNKNOWN':visit(k,A&~src.conf[j],Y+[j])
            else:assert tr[k]['status']=='REFUSED'
        for j in ids(D):out.append(dict(node=i,choice=j,Y=Y+[j],A=list(ids(A&~src.conf[j]))))
    A=bits(bank);Y=[]
    for j in z['pins']:Y.append(j);A&=~src.conf[j]
    visit(0,A,Y);return out

def run(tag,mode,cap,seconds,kind):
    src,X,d,E=actual();B=d['bank'] if tag=='conditioned' else range(src.m);pins=d['pins'] if tag=='conditioned' else [];old=json.loads((P/'selected_proofs.json').read_text())['clauses']
    if kind=='root':F=[dict(node=-1,choice=None,Y=pins,A=list(B))]
    else:
        F=frontier(src,B,json.loads((P/(tag+'-transport-10k.json')).read_text()),old);F=sorted(F,key=lambda s:(len(s['A']),s['node'],-1 if s['choice'] is None else s['choice']))
        if kind=='small':F=F[:12]
    records=[];T=collections.Counter();V=collections.Counter();t=time.monotonic()
    for scope in F:
        if time.monotonic()-t>=seconds:break
        b=set(scope['A'])|set(scope['Y']);z=solve(src,b,scope['Y'],E,X,mode,cap,min(8,max(.001,seconds-(time.monotonic()-t))));v=replay(src.C,src.n,b,E,z);depth=max(T['bestDepth'],z['T']['bestDepth']);T.update(z['T']);T['bestDepth']=depth;V.update(v);records.append(dict(scope=scope,run=z,replay=v));
    a=dict(tag=tag,mode=mode,kind=kind,cap=cap,seconds=time.monotonic()-t,inventory=len(E),scopes=len(F),visited=len(records),refused=sum(r['run']['status']=='REFUSED' for r in records),witnesses=sum(r['run']['status']=='WITNESS' for r in records),T=dict(T),replay=dict(V),records=records)
    (P/f'{tag}-{mode}-{kind}.json').write_text(json.dumps(a));print(json.dumps({k:v for k,v in a.items() if k!='records'}),flush=True)
if __name__=='__main__':
    sys.setrecursionlimit(10000);run(sys.argv[1],sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),sys.argv[5])
