# Johl Brown / DASHI; ChatGPT-assisted. Guarded projection of verified original demands.
# Omitted-side exact disjointness + retained-bank affine quotient; independent original lift.
import ctypes as ct, json, itertools, time, sys, subprocess, struct, hashlib, random
from pathlib import Path
from check_pnp_bidi_quotient_support_20261214 import bits,ids,geometry,reduce,insert,verify
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT
P=Path(__file__).resolve().parent

def guard(C,B,Y,E):
 B=set(B);Y=set(Y);E=set(E);assert not B&Y
 if Y&E:return None
 todo=E&B;rows={j:set(C[j]) for j in Y};hits={j:{k for k in todo if rows[j].intersection(C[k])} for j in Y}
 if set().union(*hits.values())!=todo:return None
 K=[]
 while todo:
  j=max(sorted(Y),key=lambda j:len(hits[j]&todo));assert hits[j]&todo;K.append(j);todo-=hits[j]
 # Delete redundant blockers, leaving inclusion-minimal guard (not minimum cardinality).
 for j in K.copy():
  if set().union(*(hits[k] for k in K if k!=j))==E&B:K.remove(j)
 assert all(any(set(C[j])&set(C[k]) for j in K) for k in E&B)
 return dict(positive=sorted(E-B),negative=sorted(K))

def replay_pinned(C,n,B,Y,path):
 M=[bits(c) for c in C];post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[post[a]|post[b]|post[c] for a,b,c in C];bank=bits(B|set(Y));root=(1<<n)-1
 for j in Y:assert root&M[j]==M[j];root^=M[j]
 D={};raw=Path(path).read_bytes();assert len(raw)%28==0;checks=0;edges=0
 for a,b,c,r in struct.iter_unpack('<QQQI',raw):
  u=a|(b<<64)|(c<<128);assert u and u&root==u and r<n and u>>r&1 and u not in D;E=post[r]
  for j in ids(post[r]&bank):
   checks+=1
   if M[j]&u!=M[j]:continue
   H=D[u^M[j]];assert E>>j&1;E=(E&~(1<<j))|(H&~conf[j]);edges+=1
  D[u]=E
 E=D.get(root);assert E is None or not E&bits(Y)
 return dict(records=len(D),checks=checks,edges=edges,rootDemand=None if E is None else list(ids(E)),sha256=hashlib.sha256(raw).hexdigest())

def run(C,n,X,R,prior,limit,seconds,cap,workdir,solver,withfabric=True):
 t=time.monotonic();B=set(X)|set(R);_,M,_,_,forms,V,rhs=geometry(C,n,X);D={}
 for j in sorted(B):insert(V[j],1<<j,D)
 q,_=reduce(rhs,D);O=[j for j in range(len(C)) if j not in B];ix={j:i for i,j in enumerate(O)};Q=[reduce(V[j],D)[0] for j in O];sat=SAT(len(O));workdir.mkdir(parents=True,exist_ok=True);events=[];learned=set();checks=0;clock=0;nodes=0;replaychecks=0;replayrecords=0;proofbytes=0;status='UNKNOWN';reason='';witness=None;fabricChecks=0;fabricGuards=0;nativeGuards=0;minSize=None;conflicts=set();literal=0
 for r in range(n):
  p=[i for i,j in enumerate(O) if r in C[j]];conflicts.update(itertools.combinations(p,2))
 for i,j in sorted(conflicts):sat.add([(i,False),(j,False)])
 f=ct.CDLL('libz3.so.4').Z3_mk_xor;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p]*3
 for k in range(len(forms)):
  a=[sat.x[i] for i,v in enumerate(Q) if v>>k&1];b=q>>k&1
  if not a:
   if b:sat.add([])
   continue
  while len(a)>1:a=[f(sat.c,a[i],a[i+1]) if i+1<len(a) else a[i] for i in range(0,len(a),2)]
  sat.assert_(sat.c,sat.s,a[0] if b else sat.api['mk_not'](sat.c,a[0]))
 def add(g):
  nonlocal literal
  k=(tuple(g['positive']),tuple(g['negative']));assert k not in learned;learned.add(k);l=[(ix[j],True) for j in k[0]]+[(ix[j],False) for j in k[1]];literal+=len(l);sat.add(l)
 try:
  while checks<64 and clock<limit and time.monotonic()-t<seconds and nodes<cap:
   res,y,clock,_,reason=sat.check(limit-clock,max(1,int(1000*(seconds-(time.monotonic()-t)))));checks+=1
   if res!=1:status='MASTER_UNSAT_UNVERIFIED' if res==-1 else 'UNKNOWN';break
   Y=[O[i] for i in y];U=0;syndrome=0
   for i in y:
    j=O[i];assert not U&M[j];U|=M[j];syndrome^=Q[i]
   assert syndrome==q;minSize=len(Y) if minSize is None else min(minSize,len(Y));gs=[]
   if withfabric:
    for i,E in enumerate(prior):
     fabricChecks+=1;g=guard(C,B,Y,E)
     if g is not None:
      k=(tuple(g['positive']),tuple(g['negative']))
      if k not in learned:add(g);gs.append(dict(index=i,**g));fabricGuards+=1
   if gs:events.append(dict(kind='fabric',candidate=Y,guards=gs,clock=clock));continue
   step=len(events);path=workdir/f'{step}.bin';b=B|set(Y);inp=' '.join(map(str,[n,len(C),len(b),len(Y)]+[r for c in C for r in c]+sorted(b)+Y))+'\n';(workdir/f'{step}.txt').write_text(inp)
   p=subprocess.run([str(solver),str(min(10000,cap-nodes)),str(path)],input=inp,text=True,capture_output=True,check=True);z=json.loads(p.stderr);nodes+=z['nodes'];v=replay_pinned(C,n,B,Y,path);replaychecks+=v['checks'];replayrecords+=v['records'];proofbytes+=path.stat().st_size;ev=dict(kind='native',candidate=Y,clock=clock,**z,replay=v,file=path.name);events.append(ev)
   if z['status']=='WITNESS':witness=list(map(int,p.stdout.split()));assert verify(C,n,witness) and set(Y)<=set(witness);status='WITNESS';break
   if z['status']=='UNKNOWN':reason='native cap';break
   E=v['rootDemand'];assert E is not None;g=guard(C,B,Y,E);assert g is not None;add(g);ev['guard']=g;nativeGuards+=1
  else:reason='outer clock/event cap'
 finally:sat.close()
 return dict(status=status,reason=reason,witness=witness,withfabric=withfabric,bank=len(B),omitted=len(O),rank=len(D),quotientDimension=len(forms)-len(D),conflicts=len(conflicts),checks=checks,rlimit=clock,nativeNodes=nodes,replayChecks=replaychecks,replayRecords=replayrecords,proofBytes=proofbytes,fabricChecks=fabricChecks,fabricGuards=fabricGuards,nativeGuards=nativeGuards,guardLiterals=literal,minSection=minSize,seconds=time.monotonic()-t,events=events)

def controls():
 rng=random.Random(369);T=dict(sources=0,subsets=0,covers=0,guardChecks=0,guarded=0,implications=0)
 for _ in range(300):
  n=rng.choice([3,6,9,12]);m=rng.randrange(1,12);C=[rng.sample(range(n),3) for j in range(m)];B={j for j in range(m) if rng.randrange(2)};O=set(range(m))-B;covers=[]
  for b in range(1<<m):
   T['subsets']+=1;Y=list(ids(b))
   if verify(C,n,Y):covers.append(set(Y));T['covers']+=1
  for r in range(n):
   E={j for j in range(m) if r in C[j]}
   for _ in range(3):
    Y={j for j in O if rng.randrange(2)};g=guard(C,B,Y,E);T['guardChecks']+=1
    if g is None:continue
    T['guarded']+=1;assert not set(g['positive'])&Y and set(g['negative'])<=Y
    for W in covers:
     T['implications']+=1;assert set(g['positive'])&W or not set(g['negative'])<=W
  T['sources']+=1
 return T
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
 C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text());prior=json.loads((P/'selected_proofs.json').read_text())['clauses'];h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 mode=sys.argv[1]
 if mode.startswith('grown'):
  z=json.loads((P/'optimized.json').read_text());B=set(X)|set(R)
  for e in z['events']:B.update(e.get('add',[]))
  R=sorted(B-set(X))
  # Only use root clauses already independently replayed by support.py.
  prior=prior+[e['replay']['rootDemand'] for e in z['events'] if e['kind']=='solve' and e['status']=='REFUSED']
 print(json.dumps(run(C,192,X,R,prior,int(sys.argv[2]),float(sys.argv[3]),100000,P/mode,P/'residual_checkpoint',mode.endswith('fabric'))))
