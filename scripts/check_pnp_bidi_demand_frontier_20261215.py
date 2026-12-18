# Independently verified disjoint open frontier of a recorded star-transport tree.
# New solves restricted to inherited A and pinned Y; no claim from a capped solve.
import json,sys,time
from pathlib import Path
from check_pnp_bidi_demand_meet_20261215 import actual,solve,replay,inventory
from check_pnp_bidi_star_transport_20261215 import replay as replay_star
P=Path(__file__).resolve().parent

def frontier(C,n,bank,z,old):
    replay_star(C,n,bank,z,old);assert z['status']=='UNKNOWN'
    S=list(map(set,C));post=[{j for j,c in enumerate(S) if r in c} for r in range(n)];events=z['events'];trace=z['trace'];out=[]
    def visit(i,A,Y):
        a=trace[i];assert a['status']=='UNKNOWN';A=set(A);Y=list(Y)
        for e in events[a['first']:a['end']]:
            k=e['kind']
            if k in ('unit','clause-force'):
                j=e['j'];Y.append(j);A={h for h in A if not S[h]&S[j]}
            elif k=='projection':A-=set(e['deleted'])
            elif k=='clause-delete':A.remove(e['j'])
            else:raise AssertionError(k)
        if 'pivot' not in a:out.append(dict(node=i,choice=None,Y=Y,A=sorted(A)));return
        r=a['pivot'];D=post[r]&A;seen=set()
        for k in a['children']:
            j=trace[k]['choice'];assert j in D-seen;seen.add(j)
            if trace[k]['status']=='UNKNOWN':visit(k,{h for h in A if not S[h]&S[j]},Y+[j])
            else:assert trace[k]['status']=='REFUSED'
        for j in sorted(D-seen):out.append(dict(node=i,choice=j,Y=Y+[j],A=sorted(h for h in A if not S[h]&S[j])))
    A=set(bank);Y=[]
    for j in z['pins']:Y.append(j);A={h for h in A if not S[h]&S[j]}
    visit(0,A,Y);return out

def campaign(C,n,front,E,X,mode,cap,seconds):
    # All scopes have a deterministic order and independent node cap.
    start=time.monotonic();out=[]
    for s in sorted(front,key=lambda x:(len(x['A']),x['node'],-1 if x['choice'] is None else x['choice'])):
        if time.monotonic()-start>=seconds:break
        B=set(s['A'])|set(s['Y']);z=solve(C,n,B,E,s['Y'],X,mode,cap,min(5,max(.001,seconds-(time.monotonic()-start))));v=replay(C,n,B,E,z)
        if z['status']=='WITNESS':assert sorted(r for j in z['witness'] for r in C[j])==list(range(n))
        out.append(dict(scope=s,run=z,replay=v))
    return dict(mode=mode,frontier=len(front),completed=len(out),refused=sum(x['run']['status']=='REFUSED' for x in out),witnesses=sum(x['run']['status']=='WITNESS' for x in out),nodes=sum(x['run']['T']['nodes'] for x in out),seconds=time.monotonic()-start,records=out)
if __name__=='__main__':
    C,X,d,E=actual();old=json.loads((P/'selected_proofs.json').read_text())['clauses'];tag=sys.argv[1];B=d['bank'] if tag=='conditioned' else range(len(C));z=json.loads((P/(tag+'-transport-10k.json')).read_text());F=frontier(C,192,B,z,old);print('frontier',len(F),flush=True)
    for mode in ('unit','indexed','demand'):
        a=campaign(C,192,F,E,X,mode,int(sys.argv[2]),float(sys.argv[3]));(P/(tag+'-front-'+mode+'.json')).write_text(json.dumps(a));print(json.dumps({k:v for k,v in a.items() if k!='records'}),flush=True)
