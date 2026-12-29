# Exhaustive small original-incidence controls for interrupted DAG lift/transfer.
import random,json,itertools
rng=random.Random(369175)
T=dict(sources=0,subsets=0,verifiedRecords=0,globalDemands=0,transferAccepted=0,transferRejected=0,unknown=0,refused=0,witness=0,exclusions=0)
for t in range(500):
 n=rng.choice([3,6,9,12]);m=rng.randrange(1,13);C=[tuple(sorted(rng.sample(range(n),3))) for _ in range(m)];M=[sum(1<<r for r in c) for c in C];R=(1<<n)-1;post=[{j for j,c in enumerate(C) if r in c} for r in range(n)];conf=[set.union(*(post[r] for r in c)) for c in C];B={j for j in range(m) if rng.random()<.6};B2=B|{j for j in range(m) if rng.random()<.5}
 covers=[]
 for b in range(1<<m):
  T['subsets']+=1;u=0;S={j for j in range(m) if b>>j&1}
  for j in S:
   if u&M[j]:break
   u|=M[j]
  else:
   if u==R:covers.append(S)
 cap=rng.randrange(0,25);D={};used=0
 def go(u):
  global used
  if used>=cap:return None
  used+=1
  if not u:return True
  if u in D:return False
  r=min((r for r in range(n) if u>>r&1),key=lambda r:sum(M[j]&u==M[j] for j in post[r]&B));a=[j for j in sorted(post[r]&B) if M[j]&u==M[j]]
  for j in a:
   z=go(u^M[j])
   if z is not False:return z
  D[u]=r;return False
 z=go(R);T['unknown' if z is None else 'witness' if z else 'refused']+=1
 if z is not None:assert z==any(s<=B for s in covers)
 E={};F={}
 for u,r in D.items():
  e=set(post[r]);a={j for j in post[r]&B if M[j]&u==M[j]}
  for j in a:assert u^M[j] in E and j in e;e.remove(j);e|=E[u^M[j]]-conf[j]
  assert all(s&e for s in covers);assert all(M[j]&u and j not in a for j in e);E[u]=e;T['verifiedRecords']+=1;T['globalDemands']+=1
  if all(u^M[j] in F for j in post[r]&B2 if M[j]&u==M[j]):F[u]=r;T['transferAccepted']+=1
  else:T['transferRejected']+=1
 for u in F:
  a=[j for j in B2 if M[j]&u==M[j]]
  for q in range(1<<len(a)):
   w=0
   for i,j in enumerate(a):
    if q>>i&1:
     if w&M[j]:break
     w|=M[j]
   else:assert w!=u
 for e in E.values():
  d=e&B2
  if not d:assert not any(s<=B2 for s in covers);continue
  h=set.intersection(*(conf[j]-{j} for j in d))&B2
  for j in h:assert not any(s<=B2 and j in s for s in covers);T['exclusions']+=1
 T['sources']+=1
print(json.dumps(T))
