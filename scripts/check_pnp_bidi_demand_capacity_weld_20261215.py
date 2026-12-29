# Replay meet origins, then compare donor collective-capacity with/without them.
import json,sys,time
from pathlib import Path
from check_pnp_bidi_demand_meet_20261215 import actual,replay,bits,ids
from check_pnp_bidi_demand_frontier_20261215 import frontier
from check_pnp_bidi_collective_capacity_20261215 import dual,verify
P=Path(__file__).resolve().parent

def acquire(C,n,d,E):
    new=[];records=[]
    for tag,B in [('full',range(len(C))),('conditioned',d['bank'])]:
        z=json.loads((P/f'{tag}-indexed-3000.json').read_text());Q=[];replay(C,n,B,E,z,Q);records.extend(dict(tag=tag,**q) for q in Q)
        for q in Q:
            c=(bits(q['guard']),bits(q['positive']))
            if c not in E and c not in new:new.append(c)
    return new,records

def run():
    C,X,d,E=actual();new,records=acquire(C,192,d,E);F=[(tuple(ids(g)),tuple(ids(p))) for g,p in E];G=F+[(tuple(ids(g)),tuple(ids(p))) for g,p in new];old=json.loads((P/'selected_proofs.json').read_text())['clauses'];out={}
    for tag,B in [('full',range(len(C))),('conditioned',d['bank'])]:
        z=json.loads((P/f'{tag}-transport-10k.json').read_text());states=frontier(C,192,B,z,old);rows=[]
        for s in states:
            Y=s['Y'];A=s['A'];r=dict(scope=s)
            for mode,H in [('base',F),('meet',G)]:
                v=dual(C,192,H,Y,A,.25)
                if v['status']=='CERT':v['proof']=verify(C,192,H,Y,A,v)
                r[mode]=v
            rows.append(r)
        out[tag]=rows
    return dict(originalClauses=len(E),newClauses=len(new),meetRecords=records,frontiers=out)
if __name__=='__main__':print(json.dumps(run()))
