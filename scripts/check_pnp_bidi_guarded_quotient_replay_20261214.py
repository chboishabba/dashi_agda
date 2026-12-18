# Separate set-incidence verifier of source-owned support and guarded pullback receipts.
import json, struct, hashlib
from pathlib import Path
P=Path(__file__).resolve().parent
C=json.loads((P/'columns.json').read_text());S=list(map(set,C));X=set(json.loads((P/'incumbent.json').read_text()));R=set(json.loads((P/'right.json').read_text()));prior=json.loads((P/'selected_proofs.json').read_text())['clauses'];n=192;root=set(range(n));posts=[{j for j,c in enumerate(S) if r in c} for r in range(n)];H=root-set.union(*(S[j] for j in X));forms=[{r} for r in H]+[{C[j][0],r} for j in sorted(X) for r in C[j][1:]];V=[{i for i,f in enumerate(forms) if len(f&c)%2} for c in S];rhs=set(range(len(H)));T=dict(banks=0,refusals=0,proofRecords=0,incidenceChecks=0,guards=0,priorGuards=0,bankGuards=0,nativeGuards=0,affineReopenings=0)
def span(B):
 D={}
 for j in sorted(B):
  v=V[j].copy()
  for p in sorted(D,reverse=True):
   if p in v:v^=D[p]
  if v:D[max(v)]=v
 return D
def quotient(v,D):
 v=v.copy()
 for p in sorted(D,reverse=True):
  if p in v:v^=D[p]
 return v
def certificate(B,Y,path,z):
 U=root-set.union(set(),*(S[j] for j in Y));D={};raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==z['sha256'];assert len(raw)%28==0
 for a,b,c,r in struct.iter_unpack('<QQQI',raw):
  u=frozenset(i for i in range(n) if (a|(b<<64)|(c<<128))>>i&1);assert u and u<=U and r in u and u not in D;E=posts[r].copy()
  for j in posts[r]&B:
   T['incidenceChecks']+=1
   if not S[j]<=u:continue
   assert j in E;E.remove(j);E|={k for k in D[u-S[j]] if not S[j]&S[k]}
  D[u]=E
 assert len(D)==z['records'];T['proofRecords']+=len(D)
 if 'unpaidDemands' in z:
  valid={frozenset(e) for e in D.values() if not e&B};assert all(frozenset(e) in valid for e in z['unpaidDemands'])
 if z['rootDemand'] is None:assert frozenset(U) not in D;return None
 E=D[frozenset(U)];assert E==set(z['rootDemand']);T['refusals']+=1;return E
for mode in ['optimized','affine','root']:
 z=json.loads((P/(mode+'.json')).read_text());B=X|R;demands=list(map(set,prior));roots=[]
 for e in z['events']:
  if e['kind']=='affine':
   normal=set(e['normal']);assert len(normal)%2 and all(len(normal&S[j])%2==0 for j in B);assert set(e['crossing'])=={j for j,c in enumerate(S) if len(normal&c)%2};D=span(B);assert quotient(rhs,D) and len(D)==e['rank'];a=set(e['add']);assert not a&B;B|=a;assert not quotient(rhs,span(B));T['affineReopenings']+=1
  elif e['kind']=='demand':
   a=set(e['add']);assert len(a)==1 and not a&B and any(not d&B and d&a for d in demands);B|=a
  else:
   assert set(e['bankColumns'])==B;v=e['replay'];E=certificate(B,[],P/mode/e['file'],v);T['banks']+=1
   if e['status']=='REFUSED':assert E is not None and not E&B;roots.append(E);demands.append(E)
   if mode!='root':demands.extend(map(set,v['unpaidDemands'])) # root and all-node lift checked by producer; root independently replayed here
  assert len(B)==e['bank']
 assert len(B)==z['finalBank']
 if mode=='optimized':G=B;Groot=roots
D=span(G);assert len(D)==122
for mode in ['grown-fabric','grown-control']:
 z=json.loads((P/('quotient_'+mode.replace('-','_')+'.json')).read_text());learned=[];inv=list(map(set,prior))+Groot
 for e in z['events']:
  Y=set(e['candidate']);assert len(Y)==len(e['candidate']) and not Y&G;assert sum(len(S[j]) for j in Y)==len(set.union(set(),*(S[j] for j in Y)));q=rhs.copy()
  for j in Y:q^=V[j]
  assert not quotient(q,D)
  assert all(Y&p or not k<=Y for p,k in learned)
  if e['kind']=='fabric':gs=[(inv[g['index']],g) for g in e['guards']];T['priorGuards']+=sum(g['index']<len(prior) for _,g in gs);T['bankGuards']+=sum(g['index']>=len(prior) for _,g in gs)
  else:
   E=certificate(G|Y,Y,P/mode/e['file'],e['replay']);assert E is not None;gs=[(E,e['guard'])];T['nativeGuards']+=1
  for E,g in gs:
   p=set(g['positive']);k=set(g['negative']);assert p==E-G and not Y&p and k<=Y and not E&Y and all(any(S[j]&S[h] for h in k) for j in E&G);learned.append((p,k));T['guards']+=1
print(json.dumps(T))
