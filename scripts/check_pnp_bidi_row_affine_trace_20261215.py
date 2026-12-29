# Independent original-set replay of the entire recorded branch trace.
# Supplied global demands must already have independently verified provenance.
import json,sys
from pathlib import Path

def verify(C,n,bank,z,demands=()):
 S=list(map(set,C));R=set(range(n));P=[{j for j,c in enumerate(S) if r in c} for r in range(n)];T=dict(nodes=0,events=0,branches=0,refused=0,open=0,units=0,removed=0,normalChecks=0);events=z['events'];trace=z['trace'];cursor=0;used=set()
 def node(i,U,A,Y,parent,choice):
  nonlocal cursor
  assert i not in used and 0<=i<len(trace);used.add(i);T['nodes']+=1;a=trace[i];assert a['parent']==parent and a['choice']==choice and a['first']==cursor;assert all(S[j]<=U for j in A)
  stop=False
  while cursor<a['end']:
   assert not stop;e=events[cursor];assert e['prefix']==Y and set(e['live'])==A;kind=e['kind'];T['events']+=1;cursor+=1
   if kind=='unit':
    r=e['row'];j=e['chosen'];assert r in U and P[r]&A=={j};U=U-S[j];A={k for k in A if not S[k]&S[j]};Y=Y+[j];T['units']+=1
   elif kind in ('demand','demand-empty'):
    E=set(demands[e['index']]);assert not E&set(Y);D=E&A
    if kind=='demand-empty':assert not D;stop=True
    else:
     assert len(D)==1;j=next(iter(D));bad={k for k in A-D if S[k]&S[j]};assert bad==set(e['removed']) and bad;A=A-bad;T['removed']+=len(bad)
   else:
    # Consecutive row certificates may share the same pre-contraction chart.
    dead=set()
    while True:
     N=set(e['normal']);assert N<=U and N;v=set()
     for r in N:v^=P[r]&A;T['normalChecks']+=len(P[r]&A)
     if e['kind']=='parity':assert not v and len(N)%2 and not dead;stop=True;break
     assert e['kind']=='row' and e['row'] in U;L=P[e['row']]&A;assert v==set(e['support']) and v<=L;bad=L-v if len(N)%2 else v;assert bad==set(e['removed']) and bad-dead;dead|=bad
     if cursor>=a['end']:break
     f=events[cursor]
     if f['kind']!='row' or f['prefix']!=Y or set(f['live'])!=A:break
     e=f;cursor+=1;T['events']+=1
    A=A-dead;T['removed']+=len(dead)
  assert cursor==a['end'];status=a['status'];children=a['children'];W=None
  if 'pivot' in a:
   r=a['pivot'];assert not stop and r in U;D=P[r]&A;seen=set();last=None
   for k in children:
    j=trace[k]['choice'];assert j in D-seen and last not in ('UNKNOWN','WITNESS');seen.add(j);T['branches']+=1;last,W=node(k,U-S[j],{h for h in A if not S[h]&S[j]},Y+[j],i,j)
   if status=='REFUSED':assert seen==D and last=='REFUSED'
   elif status=='WITNESS':assert last=='WITNESS'
   else:assert status=='UNKNOWN' and last!='WITNESS' and (last=='UNKNOWN' or seen!=D)
  else:
   assert not children
   if status=='REFUSED':assert stop or ('emptyRow' in a and a['emptyRow'] in U and not P[a['emptyRow']]&A)
   elif status=='WITNESS':assert not U and not stop;W=Y
   else:assert status=='UNKNOWN' and not stop
  T['refused']+=status=='REFUSED';T['open']+=status=='UNKNOWN';return status,W
 if trace:
  U=R.copy();A=set(bank);Y=[]
  for j in z.get('pins',[]):
   assert j in A and S[j]<=U;U-=S[j];A={k for k in A if not S[k]&S[j]};Y.append(j)
  status,W=node(0,U,A,Y,-1,-1);assert status==z['status'] and W==z['witness']
 else:assert z['status']=='UNKNOWN' and z['witness'] is None
 assert len(used)==len(trace) and cursor==len(events)
 return T

if __name__=='__main__':
 p=Path(__file__).resolve().parent;C=json.loads((p/'columns.json').read_text());D=json.loads((p/'selected_proofs.json').read_text())['clauses'];out={}
 for name in sys.argv[1:]:
  z=json.loads((p/(name+'.json')).read_text());out[name]=verify(C,192,json.loads((p/'conditioned.json').read_text())['bank'] if name.startswith('conditioned-') else range(len(C)),z,D)
 print(json.dumps(out))
