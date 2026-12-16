# Johl Brown / DASHI; ChatGPT-assisted. Original-incidence quotient and certified support reopening.
import json, struct, subprocess, time, sys, hashlib, random, itertools
from pathlib import Path
P=Path(__file__).resolve().parent
def bits(a):return sum(1<<j for j in set(a))
def ids(b):
 while b:
  v=b&-b;yield v.bit_length()-1;b^=v

def geometry(C,n,X):
 post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];M=[bits(c) for c in C];owner={r:j for j in X for r in C[j]};assert len(owner)==3*len(X);H=[r for r in range(n) if r not in owner]
 rows=H+[r for j in X for r in C[j][1:]]; forms=[1<<r for r in H]+[(1<<C[j][0])|(1<<r) for j in X for r in C[j][1:]]
 V=[bits(i for i,f in enumerate(forms) if (f&m).bit_count()%2) for m in M];rhs=(1<<len(H))-1
 assert all(V[j]==0 for j in X)
 return post,M,owner,H,forms,V,rhs

def reduce(v,basis):
 s=0
 for p in sorted(basis,reverse=True):
  if v>>p&1:w,t=basis[p];v^=w;s^=t
 return v,s

def insert(v,s,basis):
 v,t=reduce(v,basis);s^=t
 if v:basis[v.bit_length()-1]=(v,s);return True
 return False

def affine(C,n,X,B,order,optimize=True):
 _,_,_,_,forms,V,rhs=geometry(C,n,X);D={}
 for j in sorted(B):insert(V[j],1<<j,D)
 debt,_=reduce(rhs,D)
 if not debt:return dict(rank=len(D),debt=0,add=[],normal=[],crossing=[])
 # A linear functional of the quotient: a surviving nonpivot coordinate.
 p=debt.bit_length()-1;normal=bits(i for i in range(len(forms)) if reduce(1<<i,D)[0]>>p&1)
 crossing=[j for j,v in enumerate(V) if (v&normal).bit_count()%2];assert (rhs&normal).bit_count()%2 and not set(crossing)&B
 Q={};qs={j:reduce(V[j],D)[0] for j in order if j not in B};single=next((j for j,q in qs.items() if q==debt),None)
 switches=0;kernelChecks=0;initial=0
 if single is not None:add=[single];remaining=0;initial=1
 else:
  moves=[]
  for j,q in qs.items():
   r,t=reduce(q,Q)
   if not r:moves.append(t^(1<<j))
   else:Q[r.bit_length()-1]=(r,t^(1<<j))
  remaining,s=reduce(debt,Q);initial=s.bit_count() if not remaining else 0
  if optimize and not remaining:
   while True:
    best=s
    for t in moves:
     kernelChecks+=1
     if (s^t).bit_count()<best.bit_count():best=s^t
    if best==s:break
    s=best;switches+=1
  add=list(ids(s)) if not remaining else []
 if not remaining:
  q=0
  for j in add:q^=qs[j]
  assert q==debt and set(add)&set(crossing)
 # Independently map the quotient normal back to original rows.
 orig=0
 for i in ids(normal):orig^=forms[i]
 assert orig.bit_count()%2 and all((orig&bits(C[j])).bit_count()%2==0 for j in B)
 assert crossing==[j for j,c in enumerate(C) if (orig&bits(c)).bit_count()%2]
 fullNormal=[]
 if remaining:
  F=D.copy()
  for j,v in enumerate(V):insert(v,1<<j,F)
  q,_=reduce(rhs,F);assert q;p=q.bit_length()-1;f=bits(i for i in range(len(forms)) if reduce(1<<i,F)[0]>>p&1);g=0
  for i in ids(f):g^=forms[i]
  assert g.bit_count()%2 and all((g&bits(c)).bit_count()%2==0 for c in C);fullNormal=list(ids(g))
 return dict(rank=len(D),debt=debt.bit_count(),add=add,normal=list(ids(orig)),crossing=crossing,fullAffineInconsistent=bool(remaining),fullNormal=fullNormal,initialSupport=initial,kernelSwitches=switches,kernelChecks=kernelChecks)

def replay(C,n,B,path):
 M=[bits(c) for c in C];post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[post[a]|post[b]|post[c] for a,b,c in C];bm=bits(B);root=(1<<n)-1;D={};checks=edges=0
 raw=Path(path).read_bytes();assert len(raw)%28==0
 for a,b,c,r in struct.iter_unpack('<QQQI',raw):
  u=a|(b<<64)|(c<<128);assert u and u&root==u and r<n and u>>r&1 and u not in D;E=post[r]
  for j in ids(post[r]&bm):
   checks+=1
   if M[j]&u!=M[j]:continue
   H=D[u^M[j]];assert E>>j&1;E=(E&~(1<<j))|(H&~conf[j]);edges+=1
  D[u]=E
 E=D.get(root);assert E is None or not E&bm
 return dict(records=len(D),checks=checks,edges=edges,rootDemand=None if E is None else list(ids(E)),unpaidDemands=[list(ids(e)) for e in sorted({e for e in D.values() if not e&bm},key=lambda e:(e.bit_count(),e))[:64]],sha256=hashlib.sha256(raw).hexdigest())

def verify(C,n,Y):
 return len(Y)==len(set(Y)) and sorted(r for j in Y for r in C[j])==list(range(n))

def run(C,n,X,R,prior,mode,cap,per,workdir,solver,eventcap=100):
 start=time.monotonic();workdir.mkdir(parents=True,exist_ok=True);B=set(X)|set(R);post,M,owner,H,forms,V,rhs=geometry(C,n,X);events=[];demands=[set(e) for e in prior];nodes=0;status='UNKNOWN';witness=None;checks=0;rowScans=0;replayRecords=0;inputBytes=0;proofBytes=0;imports=0;last=None
 def order():
  missing=[d for d in demands if not d&B]
  return sorted(range(len(C)),key=lambda j:(-sum(j in e for e in missing),-sum(r in H for r in C[j]),len({owner[r] for r in C[j] if r in owner}),j))
 while nodes<cap and len(events)<eventcap:
  ranked=order();missing=[e for e in demands if not e&B]
  if missing:
   # Each missing prior/global clause is necessary; prioritize simultaneous hits.
   if not missing[0]:status='REFUSED_GLOBAL';break
   j=next(j for j in ranked if any(j in e for e in missing));B.add(j);events.append(dict(kind='demand',add=[j],bank=len(B),unpaid=len(missing)));continue
  if mode!='root':
   a=affine(C,n,X,B,ranked,mode=='optimized')
   if a['debt']:
    if a['fullAffineInconsistent']:status='REFUSED_AFFINE';events.append(dict(kind='affine',**a));break
    assert a['add'] and not B.intersection(a['add']);B.update(a['add']);events.append(dict(kind='affine',**a,bank=len(B)));continue
  step=len(events);f=workdir/f'{step}.bin';inp=' '.join(map(str,[n,len(C),len(B),0]+[r for c in C for r in c]+sorted(B)))+'\n';inputBytes+=len(inp);(workdir/f'{step}.txt').write_text(inp)
  cmd=[str(solver),str(min(per,cap-nodes)),str(f)]+([str(last)] if last else [])
  p=subprocess.run(cmd,input=inp,text=True,capture_output=True,check=True);z=json.loads(p.stderr);nodes+=z['nodes'];rowScans+=z['rowScans'];imports+=z['loadChecks'];proofBytes+=f.stat().st_size;v=replay(C,n,B,f);checks+=v['checks'];replayRecords+=v['records'];events.append(dict(kind='solve',bank=len(B),bankColumns=sorted(B),file=f.name,**z,replay=v));last=f
  if z['status']=='WITNESS':
   witness=list(map(int,p.stdout.split()));assert verify(C,n,witness);status='WITNESS';break
  if z['status']=='UNKNOWN':break # preserve all completed records; do not promote UNKNOWN
  E=v['rootDemand'];assert E is not None and not set(E)&B
  if not E:status='REFUSED_GLOBAL';break
  demands.append(set(E))
  if mode!='root':demands.extend(set(e) for e in v['unpaidDemands'] if set(e) not in demands)
 return dict(mode=mode,status=status,witness=witness,initialBank=len(set(X)|set(R)),finalBank=len(B),nodes=nodes,rowScans=rowScans,importChecks=imports,replayChecks=checks,replayRecords=replayRecords,inputBytes=inputBytes,proofBytes=proofBytes,seconds=time.monotonic()-start,events=events)

def controls():
 rng=random.Random(1597);T=dict(sources=0,banks=0,subsets=0,debts=0,globalInconsistent=0,reopened=0,verifiedCovers=0)
 for _ in range(200):
  n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,12))];m=len(C);X=[];U=set()
  for j,c in enumerate(C):
   if rng.randrange(2) and not U.intersection(c):X.append(j);U.update(c)
  _,_,_,_,_,V,rhs=geometry(C,n,X);full=[]
  for s in range(1<<m):
   T['subsets']+=1;Y=list(ids(s));q=0
   for j in Y:q^=V[j]
   if q==rhs:full.append(set(Y))
   if verify(C,n,Y):assert q==rhs;T['verifiedCovers']+=1
  for _ in range(4):
   B=set(X)|{j for j in range(m) if rng.randrange(2)};a=affine(C,n,X,B,list(range(m)));T['banks']+=1;assert bool(a['debt'])==not_any(full,B)
   if a['debt']:
    T['debts']+=1;assert all(set(a['crossing'])&y for y in full)
    if a['fullAffineInconsistent']:assert not full;T['globalInconsistent']+=1
    else:assert any(y<=B|set(a['add']) for y in full);T['reopened']+=1
  T['sources']+=1
 return T

def not_any(full,B):return not any(y<=B for y in full)
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
 C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text());prior=json.loads((P/'selected_proofs.json').read_text())['clauses'];h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 mode=sys.argv[1];z=run(C,192,X,R,prior,mode,int(sys.argv[2]),int(sys.argv[3]),P/mode,P/'residual_checkpoint',int(sys.argv[4]) if len(sys.argv)>4 else 100);print(json.dumps(z))
