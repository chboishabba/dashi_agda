import random,json,itertools
from check_pnp_bidi_adaptive_lifted_master_20261214 import solve
from check_pnp_bidi_adaptive_lifted_replay_20261214 import verify_events
rng=random.Random(369175);T=dict(sources=0,subsets=0,oracle=0,witness=0,unsat=0,unknown=0,paths=0,edges=0,proofUses=0,zeroCap=0)
for _ in range(100):
 n=rng.choice([3,6,9,12]);m=rng.randrange(1,12);C=[rng.sample(range(n),3) for j in range(m)]
 def packing():
  p=[];used=set();order=list(range(m));rng.shuffle(order)
  for j in order:
   if rng.randrange(2) and not used.intersection(C[j]):used.update(C[j]);p.append(j)
  return p
 L=packing();R=packing();cover=[]
 for b in range(1<<m):
  T['subsets']+=1;Y=[j for j in range(m) if b>>j&1];rows=[r for j in Y for r in C[j]]
  if len(rows)==n and len(set(rows))==n:cover.append(set(Y))
 inv=[dict(exterior=[j for j,c in enumerate(C) if r in c]) for r in range(n)]
 for mode in ['adaptive','allrows','fabric','direct']:
  z=solve(C,n,L,R,inv,mode,1000000,2);assert z['status']==('WITNESS' if cover else 'MASTER_UNSAT_UNVERIFIED'),(C,z)
  T['oracle']+=1;T['witness']+=bool(cover);T['unsat']+=not cover;a=verify_events(C,n,L,R,inv,z);T['paths']+=a['paths'];T['edges']+=a['pathEdges'];T['proofUses']+=len(a['proofIndices'])
  q=solve(C,n,L,R,inv,mode,0,2);assert q['status']=='UNKNOWN';T['zeroCap']+=1
 T['sources']+=1
print(json.dumps(T))
