# Johl Brown / DASHI; ChatGPT-assisted. Classical GF(2) elimination,
# exact-one row support projection and bounded original-incidence search.
import json,sys,time,random
from pathlib import Path
P=Path(__file__).resolve().parent

def bits(a):return sum(1<<j for j in set(a))
def ids(b):
 while b:
  q=b&-b;yield q.bit_length()-1;b^=q

def solve(C,n,bank,mode='affine',cap=1000,seconds=15,priority=(),demands=(),pins=()):
 assert all(len(c)==len(set(c))==3 and all(0<=r<n for r in c) for c in C)
 m=len(C);M=[bits(c) for c in C];post=[bits(j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[post[a]|post[b]|post[c] for a,b,c in C];prio=set(priority);E=[bits(e) for e in demands];start=time.monotonic();T=dict(nodes=0,rowScans=0,globalXors=0,readbackXors=0,localXors=0,localForms=0,rounds=0,normalEvents=0,affineDeleted=0,affineRefusals=0,globalDemandChecks=0,demandDeleted=0,demandRefusals=0,bestDepth=0,forced=0);events=[];trace=[]
 def contract(U,A,Y):
  # Restrict original row equations to live original columns. Every row RHS=1.
  D={}
  for r in ids(U):
   v=post[r]&A;p=1<<r
   while v and v.bit_length()-1 in D:
    w,q=D[v.bit_length()-1];v^=w;p^=q;T['globalXors']+=1
   if v:D[v.bit_length()-1]=(v,p)
   elif p.bit_count()%2:
    events.append(dict(kind='parity',prefix=Y.copy(),live=list(ids(A)),normal=list(ids(p))));T['affineRefusals']+=1;return None
  # Read every x_j as a linear form in free bits plus a constant. p tracks
  # which original residual rows certify x_j + form_j = parity(p).
  forms={j:(1<<j,0) for j in ids(A)}
  for j,(v,p) in sorted(D.items()):
   f=0
   for k in ids(v^(1<<j)):
    a,b=forms[k];f^=a;p^=b;T['readbackXors']+=1
   forms[j]=(f,p)
  # Within a row, all realizable local bit patterns must lie in this
  # projected affine image. Relations of the free forms give its exact
  # annihilator. Intersect with the row's one-hot vectors.
  removed=0
  for r in ids(U):
   L=post[r]&A;K={}
   for j in ids(L):
    f,p=forms[j];s=1<<j;T['localForms']+=1
    while f and f.bit_length()-1 in K:
     g,q,t=K[f.bit_length()-1];f^=g;p^=q;s^=t;T['localXors']+=1
    if f:K[f.bit_length()-1]=(f,p,s);continue
    bad=(L&~s) if p.bit_count()%2 else s
    if bad&~removed:
     assert p and not p&~U and bad&~A==0
     events.append(dict(kind='row',prefix=Y.copy(),live=list(ids(A)),row=r,normal=list(ids(p)),support=list(ids(s)),removed=list(ids(bad))))
     T['normalEvents']+=1;T['affineDeleted']+=(bad&~removed).bit_count();removed|=bad
     if 'batch' not in mode:return A&~removed
     if L&~removed==0:return A&~removed
  return A&~removed
 def dfs(U,A,Y,parent=-1,choice=-1):
  if T['nodes']>=cap or time.monotonic()-start>=seconds:return 'UNKNOWN',None
  node=len(trace);rec=dict(parent=parent,choice=choice,first=len(events),children=[]);trace.append(rec)
  T['nodes']+=1;T['bestDepth']=max(T['bestDepth'],len(Y))
  def finish(status,W=None):
   rec['status']=status;rec.setdefault('end',len(events));return status,W
  if not U:return finish('WITNESS',Y)
  while True:
   if time.monotonic()-start>=seconds:return finish('UNKNOWN')
   if not U:return finish('WITNESS',Y)
   T['rounds']+=1;P0=min(((post[r]&A,r) for r in ids(U)),key=lambda z:z[0].bit_count());T['rowScans']+=U.bit_count();L,r=P0
   if not L:rec['emptyRow']=r;return finish('REFUSED')
   if 'unit' in mode and L.bit_count()==1:
    j=L.bit_length()-1;events.append(dict(kind='unit',prefix=Y.copy(),live=list(ids(A)),row=r,chosen=j));T['forced']+=1;Y=Y+[j];U^=M[j];A&=~conf[j];T['bestDepth']=max(T['bestDepth'],len(Y));continue
   if 'fabric' in mode:
    # Conditional original global demand. A unique possible payment forces
    # removal of its original conflicts; keep the payment itself live.
    selected=bits(Y);change=False
    for i,e in enumerate(E):
     T['globalDemandChecks']+=1
     if e&selected:continue
     d=e&A
     if not d:T['demandRefusals']+=1;events.append(dict(kind='demand-empty',prefix=Y.copy(),live=list(ids(A)),index=i));return finish('REFUSED')
     if d.bit_count()==1:
      j=d.bit_length()-1;bad=A&conf[j]&~d
      if bad:
       T['demandDeleted']+=bad.bit_count();events.append(dict(kind='demand',prefix=Y.copy(),live=list(ids(A)),index=i,removed=list(ids(bad))));A&=~bad;change=True;break
    if change:continue
   if mode in ('base','unit'):break
   A1=contract(U,A,Y)
   if A1 is None:return finish('REFUSED')
   if A1==A:break
   A=A1
  rec['end']=len(events);rec['pivot']=r
  for j in sorted(ids(L),key=lambda j:(j not in prio,j)):
   assert M[j]&U==M[j];k=len(trace)
   z,W=dfs(U^M[j],A&~conf[j],Y+[j],node,j)
   if len(trace)>k:rec['children'].append(k)
   if z!='REFUSED':return finish(z,W)
  return finish('REFUSED')
 U=(1<<n)-1;A=bits(bank)
 for j in pins:
  assert A>>j&1 and M[j]&U==M[j];U^=M[j];A&=~conf[j]
 status,W=dfs(U,A,list(pins))
 if W is not None:assert sorted(r for j in W for r in C[j])==list(range(n))
 return dict(mode=mode,status=status,witness=W,cap=cap,pins=list(pins),seconds=time.monotonic()-start,T=T,events=events,trace=trace)

def replay(C,n,events,demands=()):
 # Separate set-based local certificate validation. Does not certify whole DFS.
 S=list(map(set,C));R=set(range(n));post=[{j for j,c in enumerate(S) if r in c} for r in range(n)];T=dict(events=0,removed=0,parity=0,incidenceChecks=0)
 for e in events:
  Y=e['prefix'];A=set(e['live']);paid=set()
  for j in Y:assert not paid&S[j];paid|=S[j]
  U=R-paid;assert all(S[j]<=U for j in A)
  if e['kind']=='unit':assert post[e['row']]&A=={e['chosen']} and e['row'] in U
  elif e['kind'].startswith('demand'):
   d=set(demands[e['index']]);assert not set(Y)&d;L=d&A
   if e['kind']=='demand-empty':assert not L
   else:
    assert len(L)==1;j=next(iter(L));bad={k for k in A-L if S[j]&S[k]};assert bad==set(e['removed']);T['removed']+=len(bad)
  else:
   N=set(e['normal']);assert N<=U;v=set()
   for r in N:v^=post[r]&A;T['incidenceChecks']+=len(post[r]&A)
   if e['kind']=='parity':assert not v and len(N)%2;T['parity']+=1
   else:
    L=post[e['row']]&A;assert e['row'] in U and v==set(e['support']) and v<=L
    bad=L-v if len(N)%2 else v;assert bad and bad==set(e['removed']);T['removed']+=len(bad)
  T['events']+=1
 return T

def controls():
 from check_pnp_bidi_row_affine_trace_20261215 import verify
 rng=random.Random(3691597);T=dict(sources=0,subsets=0,comparisons=0,events=0,removed=0,parity=0)
 for _ in range(250):
  n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,13))];bank=[j for j in range(len(C)) if rng.randrange(5)];D=[[j for j,c in enumerate(C) if r in c] for r in range(n)];full=False
  for s in range(1<<len(bank)):
   T['subsets']+=1;W=[bank[j] for j in ids(s)];full|=sorted(r for j in W for r in C[j])==list(range(n))
  for mode in ('base','affine','fabric','batch','batch-fabric','unit','unit-batch','unit-batch-fabric'):
   a=solve(C,n,bank,mode,100000,5,demands=D);assert a['status']==('WITNESS' if full else 'REFUSED'),a;v=replay(C,n,a['events'],D);verify(C,n,bank,a,D);T['comparisons']+=1
   for k in ('events','removed','parity'):T[k]+=v[k]
   assert solve(C,n,bank,mode,0,1,demands=D)['status']=='UNKNOWN'
  T['sources']+=1
 return T

def actual():
 C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text());D=json.loads((P/'selected_proofs.json').read_text())['clauses'];h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 return C,X,R,D
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
 C,X,R,D=actual();B=range(len(C));pins=[]
 if len(sys.argv)>4 and sys.argv[4]=='conditioned':
  z=json.loads((P/'conditioned.json').read_text());B=z['bank'];pins=z['pins']
 a=solve(C,192,B,sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),X,D,pins);a['replay']=replay(C,192,a['events'],D);print(json.dumps(a))
