# Independent set-incidence verification of actual parity countermodels and added conflicts.
import json,itertools
from pathlib import Path
from check_pnp_bidi_parity_predecessor_20261214 import actual
P=Path(__file__).resolve().parent
C,B,G=actual();O=set(range(len(C)))-B;post=[{j for j,c in enumerate(C) if r in c} for r in range(192)];D={}
for j in sorted(B):
 v=set(C[j])
 while v and max(v) in D:v^=D[max(v)]
 assert v;D[max(v)]=v
T={'rank':len(D),'events':0,'conflicts':0,'rowChecks':0}
for f in sorted(P.glob('parity-*.json'))+sorted(P.glob('sparse-master-*.json')):
 z=json.loads(f.read_text());mode=z.get('mode');ev=z.get('events',[])
 if not isinstance(ev,list):continue
 pairs={tuple(sorted((j,k))) for p in post for j,k in itertools.combinations(p&O,2)}
 for e in ev:
  Y=set(e['candidate']) if 'candidate' in e else set(e['omitted'])|set(e['retained']);assert all(not ({j,k}<=Y) for j,k in pairs);counts=[len(Y&p) for p in post];assert all(v%2==1 for v in counts);assert sum(v-1 for v in counts)==e['excess'];r=e['row'];assert counts[r]>1;T['rowChecks']+=len(post)
  if 'guard' in f.name:assert all(any((l>0)==(abs(l)-1 in Y) for l in g) for g in G)
  old=len(pairs)
  if mode=='pair':pairs.add(tuple(sorted(Y&post[r])[:2]))
  else:pairs.update(itertools.combinations(sorted(post[r]),2))
  assert len(pairs)-old==e['added'];T['events']+=1;T['conflicts']+=e['added']
print(json.dumps(T))
