# Original open-frontier extraction and weighted proof receiver.
import json,time,sys
from pathlib import Path
from check_pnp_bidi_collective_capacity_20261215 import inventory,dual,verify,replay
from check_pnp_bidi_star_projection_20261215 import bits,ids
P=Path(__file__).resolve().parent

def frontier(C,n,bank,z,old):
    replay(C,n,bank,z,old)
    S=list(map(set,C));post=[{j for j,c in enumerate(S) if r in c} for r in range(n)];E=z['events'];tr=z['trace'];out=[]
    def node(i,A,Y):
        a=tr[i];assert a['status']=='UNKNOWN';A=set(A);Y=list(Y)
        for e in E[a['first']:a['end']]:
            k=e['kind']
            if k in ('unit','clause-force'):
                j=e['j'];Y.append(j);A={h for h in A if not S[h]&S[j]}
            elif k=='projection':A-=set(e['deleted'])
            elif k=='clause-delete':A.remove(e['j'])
            else:raise AssertionError(k)
        if 'pivot' not in a:
            out.append(dict(node=i,choice=None,Y=Y,A=sorted(A)));return
        r=a['pivot'];D=post[r]&A;seen=set()
        for k in a['children']:
            j=tr[k]['choice'];assert j in D-seen;seen.add(j)
            if tr[k]['status']=='UNKNOWN':node(k,{h for h in A if not S[h]&S[j]},Y+[j])
            else:assert tr[k]['status']=='REFUSED'
        for j in sorted(D-seen):out.append(dict(node=i,choice=j,Y=Y+[j],A=sorted(h for h in A if not S[h]&S[j])))
    A=set(bank);Y=[]
    for j in z['pins']:Y.append(j);A={h for h in A if not S[h]&S[j]}
    assert z['status']=='UNKNOWN';node(0,A,Y);return out

def bound(C,n,v,Y,A):
    Y=set(Y);A=set(A);assert not Y&A
    if not set(v['guard'])<=Y:return None
    paid=sum(w for j,w in v['deficit'] if j in Y);live=[(j,w) for j,w in v['deficit'] if j in A]
    total=paid+sum(w for _,w in live);rowmax=[0]*n
    for j,w in live:
        for r in C[j]:rowmax[r]=max(rowmax[r],w)
    cap=paid+sum(rowmax)//3
    assert cap<=total
    return dict(OR=not paid and not live,sum=total,row=cap,gap=v['gap'],paid=paid)

def actual():
    C=json.loads((P/'columns.json').read_text());old=json.loads((P/'selected_proofs.json').read_text())['clauses'];d=json.loads((P/'conditioned.json').read_text());logs=[json.loads((P/(tag+'-transport-10k.json')).read_text()) for tag in ('full','conditioned')];E=inventory(C,192,old,logs);prev=json.loads((P/'collective-actual.json').read_text());pool=[]
    for tag,ev in prev['events'].items():
        for i,x in enumerate(ev):
            for mode,F in [('rows',E[:192]),('all',E)]:
                z=x[mode]
                if z['status']!='CERT':continue
                v=verify(C,192,F,x['Y'],x['A'],z);assert v==z['proof'];pool.append((tag,i,mode,v))
    out={}
    for tag,z,B in zip(('full','conditioned'),logs,(list(range(len(C))),d['bank'])):
        result=[]
        for x in frontier(C,192,B,z,old):
            Y=x['Y'];A=x['A'];hits={};matches=0
            for tag0,i,mode,v in pool:
                b=bound(C,192,v,Y,A)
                if b is None:continue
                matches+=1
                for test,ok in [('OR',b['OR']),('sum',b['sum']<b['gap']),('row',b['row']<b['gap'])]:
                    if ok and test not in hits:hits[test]=dict(origin=[tag0,i,mode],**b)
            x['transport']=hits;x['activated']=matches
            for mode,F in [('rows',E[:192]),('all',E)]:
                p=dual(C,192,F,Y,A);x[mode]=p
                if p['status']=='CERT':p['proof']=verify(C,192,F,Y,A,p)
            result.append(x)
        out[tag]=result
    return out
if __name__=='__main__':print(json.dumps(actual()))
