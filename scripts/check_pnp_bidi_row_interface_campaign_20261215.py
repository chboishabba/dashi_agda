"""Reopen original archived scopes through the existing independent replay."""
import collections,json,sys,time
from check_pnp_bidi_row_interface_20261215 import *
from check_pnp_bidi_collective_campaign_20261215 import frontier
from check_pnp_bidi_collective_implication_20261215 import Source

def campaign(tag,cap=2048,work=60000,seconds=2,sample=None,baseline=False):
    C=json.loads((P/'columns.json').read_text());n=192;src=Source(C,n);old=json.loads((P/'selected_proofs.json').read_text())['clauses'];d=json.loads((P/'conditioned.json').read_text());B=d['bank'] if tag=='conditioned' else list(range(len(C)));pins=d['pins'] if tag=='conditioned' else []
    h=2166136261
    for c in C:
        for r in c:h=((h^r)*16777619)&0xffffffff
    assert h==2953556593
    F=frontier(src,B,json.loads((P/(tag+'-transport-10k.json')).read_text()),old);F=[dict(node=-1,choice=None,Y=pins,A=B)]+(sorted(F,key=lambda q:(len(q['A']),q['node'],-1 if q['choice'] is None else q['choice']))[:sample] if sample is not None else F);out=[]
    arms=[('forward','natural',False),('forward','greedy',False),('bidi','greedy',False)]
    if not baseline:arms.extend([('forward','greedy',True),('bidi','greedy',True)])
    for scope in F:
        A=set(scope['A'])|set(scope['Y']);record=dict(scope=scope)
        for mode,policy,affine in arms:
            z=solve(C,n,A,scope['Y'],policy,mode,cap,work,seconds,affine);z['replay']=verify(C,n,A,z);record[mode+'-'+policy+('-affine' if affine else '')]=z
        out.append(record)
    (P/(tag+'-interface'+('-baseline2048' if baseline else '')+'.json')).write_text(json.dumps(out));return summarize(out)

def summarize(out):
    result={}
    for name in out[0]:
        if name=='scope':continue
        a=[r[name] for r in out];T=collections.Counter(z['status'] for z in a);result[name]=dict(statuses=dict(T),root={**a[0]['T'],'status':a[0]['status']},closed=[i for i,z in enumerate(a) if z['status']=='REFUSED'],witness=[i for i,z in enumerate(a) if z['status']=='WITNESS'],work=sum(z['T']['work'] for z in a),duplicates=sum(z['T']['duplicates'] for z in a),layers=sum(z['replay']['completeLayers'] for z in a),checks=sum(z['replay']['transitionChecks'] for z in a),gap=sum(z['T']['gap'] for z in a),affineTests=sum(z['T']['affineTests'] for z in a),affineRejected=sum(z['T']['affineRejected'] for z in a),basisColumns=sum(z['T']['basisColumns'] for z in a),seconds=sum(z['seconds'] for z in a))
    return result
if __name__=='__main__':print(json.dumps(campaign(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 and sys.argv[5]!='all' else None,len(sys.argv)>6 and sys.argv[6]=='baseline')),flush=True)
