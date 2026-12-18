# Johl Brown / DASHI; ChatGPT-assisted. GF(2) unique predecessor + original
# conflict separation. Classical Gaussian elimination and lazy SAT constraints.
import ctypes as ct, itertools, json, random, sys, time
from pathlib import Path
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT
from check_pnp_bidi_quotient_support_20261214 import bits,ids,insert,reduce,verify
P=Path(__file__).resolve().parent

def chart(C,n,B):
 B=sorted(B); O=sorted(set(range(len(C)))-set(B)); M=[bits(c) for c in C];D={}
 for i,j in enumerate(B):insert(M[j],1<<i,D)
 if len(D)!=len(B):return None
 q,t=reduce((1<<n)-1,D); vals=[reduce(M[j],D) for j in O]
 # Independent original incidence readback of every column and target.
 def expand(s):
  v=0
  for i in ids(s):v^=M[B[i]]
  return v
 assert expand(t)^q==(1<<n)-1
 for j,(v,s) in zip(O,vals):assert expand(s)^v==M[j]
 return B,O,q,t,vals

def solve(C,n,bank,mode='row',guards=(),limit=10000000,seconds=12,cap=192):
 start=time.monotonic(); ch=chart(C,n,bank)
 if ch is None:return dict(status='RANK_DEFICIENT')
 B,O,q,t,vals=ch;m=len(O);ix={j:i for i,j in enumerate(O+B)};s=SAT(len(C));posts=[[j for j,c in enumerate(C) if r in c] for r in range(n)];os=set(O);T=dict(calls=0,rlimit=0,defined=0,xorNodes=0,initialConflicts=0,addedConflicts=0,guardClauses=0,modelRows=0);defined=set();pairs=set();active=set();events=[];status='UNKNOWN';W=None;reason='';best=None
 lib=ct.CDLL('libz3.so.4');f=lib.Z3_mk_xor;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p]*3
 def xor(v,b):
  a=[s.x[i] for i in v]
  if not a:
   if b:s.add([])
   return
  T['xorNodes']+=len(a)-1
  while len(a)>1:a=[f(s.c,a[i],a[i+1]) if i+1<len(a) else a[i] for i in range(0,len(a),2)]
  s.assert_(s.c,s.s,a[0] if b else s.api['mk_not'](s.c,a[0]))
 def define(j):
  if j in os or j in defined:return
  k=ix[j]-m;xor([ix[j]]+[i for i,(_,v) in enumerate(vals) if v>>k&1],t>>k&1);defined.add(j);T['defined']+=1
 def conflict(j,k,initial=False):
  p=tuple(sorted((j,k)))
  if p in pairs:return
  define(j);define(k);s.add([(ix[j],False),(ix[k],False)]);pairs.add(p);T['initialConflicts' if initial else 'addedConflicts']+=1
 for r in range(n):xor([i for i,(v,_) in enumerate(vals) if v>>r&1],q>>r&1)
 for p in posts:
  for j,k in itertools.combinations([j for j in p if j in os],2):conflict(j,k,True)
 for g in guards:
  assert all(abs(l)-1 in os for l in g);s.add([(ix[abs(l)-1],l>0) for l in sorted(g)]);T['guardClauses']+=1
 if mode=='eager':
  for p in posts:
   for j,k in itertools.combinations(p,2):conflict(j,k)
 try:
  while T['calls']<cap and T['rlimit']<limit and time.monotonic()-start<seconds:
   r,y,clock,_,reason=s.check(limit-T['rlimit'],max(1,int((seconds-(time.monotonic()-start))*1000)));T['calls']+=1;T['rlimit']=clock
   if r!=1:status='UNSAT_UNVERIFIED' if r==-1 else 'UNKNOWN';break
   Y=[i for i in y if i<m];v=q;z=t
   for i in Y:a,b=vals[i];v^=a;z^=b
   assert not v;W0=set(O[i] for i in Y)|set(B[i] for i in ids(z));assert all((ix[j] in y)==(j in W0) for j in defined)
   counts=[len(W0.intersection(p)) for p in posts];T['modelRows']+=n;assert all(a%2==1 for a in counts);bad=[r for r,a in enumerate(counts) if a>1];excess=sum(a-1 for a in counts);best=excess if best is None else min(best,excess)
   if not bad:assert verify(C,n,list(W0));W=sorted(W0);status='WITNESS';break
   r=min(bad,key=lambda r:(-counts[r],len(posts[r]),r));p=posts[r];before=len(pairs)
   if mode=='pair':
    j,k=sorted(W0.intersection(p))[:2];conflict(j,k)
   else:
    assert r not in active;active.add(r)
    for j,k in itertools.combinations(p,2):conflict(j,k)
   assert len(pairs)>before;events.append(dict(omitted=[O[i] for i in Y],retained=[B[i] for i in ids(z)],row=r,excess=excess,added=len(pairs)-before,defined=len(defined)))
  else:reason='outer cap'
 finally:s.close()
 return dict(mode=mode,status=status,witness=W,reason=reason,bank=len(B),omitted=len(O),quotient=n-len(B),bestExcess=best,T=T,events=events,seconds=time.monotonic()-start)

def controls():
 rng=random.Random(369);T=dict(sources=0,rankDeficient=0,subsets=0,compatible=0,witnesses=0,comparisons=0,events=0)
 for _ in range(200):
  n=rng.choice([3,6,9,12]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,12))];B={j for j in range(len(C)) if rng.randrange(2)};ch=chart(C,n,B)
  if ch is None:T['rankDeficient']+=1;continue
  T['sources']+=1;B,O,q,t,vals=ch;full=[]
  for b in range(1<<len(C)):
   W=list(ids(b));T['subsets']+=1
   if verify(C,n,W):full.append(set(W))
  for y in range(1<<len(O)):
   v=q;z=t
   for i in ids(y):a,b=vals[i];v^=a;z^=b
   if v:continue
   T['compatible']+=1;W=[O[i] for i in ids(y)]+[B[i] for i in ids(z)];assert all(sum(r in C[j] for j in W)%2 for r in range(n))
   assert verify(C,n,W)==any(set(W)==f for f in full)
  for mode in ('pair','row','eager'):
   a=solve(C,n,B,mode,limit=1000000,seconds=2,cap=10000);assert a['status']==('WITNESS' if full else 'UNSAT_UNVERIFIED'),a;T['comparisons']+=1;T['witnesses']+=bool(full);T['events']+=len(a['events'])
 return T

def actual():
 C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text());B=set(X+R)
 for e in json.loads((P/'optimized.json').read_text())['events']:B.update(e.get('add',[]))
 assert len(B)==185;h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 G=set()
 for name in ('quotient_grown_fabric','quotient_grown_control'):
  for e in json.loads((P/(name+'.json')).read_text())['events']:
   for g in e['guards'] if e['kind']=='fabric' else [e['guard']]:G.add(tuple(sorted([j+1 for j in g['positive']]+[-j-1 for j in g['negative']])))
 return C,B,sorted(G)
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
 C,B,G=actual();mode=sys.argv[1];print(json.dumps(solve(C,192,B,mode.split('-')[0],G if mode.endswith('-guard') else (),cap=193)))
