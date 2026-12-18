# Independent event and original checkpoint provenance replay.
import json,sys,struct,hashlib,random,time
from pathlib import Path
from check_pnp_bidi_adaptive_lifted_master_20261214 import actual
P=Path(__file__).resolve().parent

def verify_events(C,n,L,R,inv,z):
 O=list(L)+[j for j in R if j not in L];g0=len(O);g1=g0+1;left=[g0]*n;right=[g1]*n
 for i,j in enumerate(O):
  a=left if i<len(L) else right
  for r in C[j]:assert a[r] in (g0,g1);a[r]=i
 active=set(range(n)) if z['mode']=='direct' else set();learned=[];checks=0;paths=0;proofs=set()
 for a in z['events']:
  Y=set(a['candidate']);assert len(Y)==len(a['candidate']);paid=set();allrows=set()
  for j in Y:
   assert not allrows.intersection(C[j]);allrows.update(C[j])
   if j not in O:paid.update(C[j])
  assert active<=allrows and all(Y.intersection(d) for d in learned)
  path=a['path'];assert path and path[0][0]==g1 and path[-1][1]==g0 and all(x[1]==y[0] for x,y in zip(path,path[1:]));labels=set()
  for l,h,lab in path:
   if lab is None:assert any(l==u and h==v for u,v in zip(left,right))
   else:
    r,b=lab;assert 0<=r<n and b==int(r in paid);labels.add(r);u,v=left[r],right[r]
    assert ((l,h)==(v,u) if not b else (l,h) in [(u,g0),(g1,v)])
   checks+=1
  missing=labels-allrows;assert missing and not missing&active
  expected=set(range(n))-allrows if z['mode']=='allrows' else missing
  assert set(a['rows'])==expected and len(a['rows'])==len(expected);active|=expected
  for i in a['proofIndices']:
   d=set(inv[i]['exterior']);assert not Y&d and d not in learned;learned.append(d);proofs.add(i)
  paths+=1
 assert sorted(active)==z['activated'];assert len(learned)==z['T']['proofClauses'];assert len(active)==z['T']['rowClauses']
 if z['witness'] is not None:
  W=z['witness'];assert len(W)==len(set(W));rows=[r for j in W for r in C[j]];assert len(rows)==n and set(rows)==set(range(n))
 return dict(paths=paths,pathEdges=checks,proofIndices=sorted(proofs),activated=len(active))

def replay_checkpoint(C,source,checkpoint,inv,indices):
 v=list(map(int,Path(source).read_text().split()));n,m,k,p=v[:4];assert [v[4+3*j:7+3*j] for j in range(m)]==C
 B=set(v[4+3*m:4+3*m+k]);X=v[-p:] if p else [];root=(1<<n)-1;mask=[sum(1<<r for r in c) for c in C];post=[[] for _ in range(n)]
 for j,c in enumerate(C):
  for r in c:post[r].append(j)
 allpost=[sum(1<<j for j in a) for a in post];opts=[[j for j in a if j in B] for a in post];conf=[allpost[a]|allpost[b]|allpost[c] for a,b,c in C]
 for j in X:assert root&mask[j]==mask[j];root^=mask[j]
 target={int(inv[i]['residual'],16):sum(1<<j for j in inv[i]['exterior']) for i in indices};D={};h=hashlib.sha256();checks=edges=found=0;start=time.monotonic()
 with open(checkpoint,'rb') as f:
  while data:=f.read(28*16384):
   assert len(data)%28==0;h.update(data)
   for a,b,c,r in struct.iter_unpack('<QQQI',data):
    u=a|(b<<64)|(c<<128);assert u and u&root==u and r<n and u>>r&1 and u not in D;E=allpost[r]
    for j in opts[r]:
     checks+=1
     if mask[j]&u!=mask[j]:continue
     H=D[u^mask[j]];assert E>>j&1 and not(H>>j&1);E=(E&~(1<<j))|(H&~conf[j]);edges+=1
    D[u]=E
    if u in target:assert E==target.pop(u);found+=1
 assert not target
 return dict(records=len(D),incidenceChecks=checks,discharges=edges,selectedProofs=found,sha256=h.hexdigest(),seconds=time.monotonic()-start)

if __name__=='__main__':
 C,L,R=actual();f=json.load(open(sys.argv[1]));inv=f['frontier'];z={};I=set();run=Path(sys.argv[4]) if len(sys.argv)>4 else P
 for name in ['direct','adaptive','allrows','fabric']:
  a=verify_events(C,192,L,R,inv,json.loads((run/(name+'.json')).read_text()));I.update(a['proofIndices']);z[name]=a
 if len(sys.argv)>3:z['checkpoint']=replay_checkpoint(C,sys.argv[2],sys.argv[3],inv,I);assert z['checkpoint']['sha256']==f['checkpointSha256']
 print(json.dumps(z))
