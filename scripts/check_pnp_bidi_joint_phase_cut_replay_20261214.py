# Independent scoped path exclusion verifier. Uses original sets and DFS,
# not the producer's transitive closure. Scope is the supplied live bank.
import json,sys
from check_pnp_bidi_joint_phase_cut_20261214 import actual
def verify(C,n,L,R,records):
 O=set(L)|set(R);right=set(R)-set(L);ext=set(range(len(C)))-O;g0=-1;g1=-2
 l=[g0]*n;h=[g1]*n
 for j in L:
  for r in C[j]:assert l[r]==g0;l[r]=j
 for j in right:
  for r in C[j]:assert h[r]==g1;h[r]=j
 total=0
 for z in records:
  A=set(z['A']);Y=z['Y'];j=z['j'];assert len(A)==len(z['A']) and A<=ext and set(Y)<=ext and len(Y)==len(set(Y));paid=set()
  for k in Y:assert not paid.intersection(C[k]);paid.update(C[k])
  assert all(not paid.intersection(C[k]) for k in A)
  def graph(extra=(),pins=()):
   G={k:set() for k in O|{g0,g1}}
   for r in range(n):
    G[l[r]].add(h[r]);available=any(r in C[k] for k in A)
    if r in paid:G[l[r]].add(g0);G[g1].add(h[r])
    elif not available or r in extra:G[h[r]].add(l[r])
   for k in pins:
    for r in C[k]:G[l[r]].add(g0);G[g1].add(h[r])
   seen={g1};todo=[g1]
   while todo:
    for k in G[todo.pop()]-seen:seen.add(k);todo.append(k)
   return g0 in seen
  assert not graph();D=[]
  paths=z['paths'] if 'paths' in z else [z['path1'],z['path2']]
  for path in paths:
   assert len(path)==len(set(path)) and all(0<=r<n and r not in paid for r in path) and graph(path)
   D.append({k for k in A if set(C[k]).intersection(path)})
  assert j in D[0] and not graph(pins=[j])
  if 'paths' not in z:
   for k in D[1]:
    total+=1;assert j!=k and (set(C[j]).intersection(C[k]) or graph(pins=[j,k]))
  else:
   # Independent complete replay of the small scoped transversal refusal.
   def possible(S,covered):
    remaining=[d for d in D if not d.intersection(S)]
    if not remaining:return True
    for k in sorted(min(remaining,key=len)):
     if covered.intersection(C[k]) or graph(pins=list(S|{k})):continue
     if possible(S|{k},covered|set(C[k])):return True
    return False
   assert not possible({j},set(C[j]))
 return dict(verifiedScopedExclusions=len(records),partnerChecks=total)
if __name__=='__main__':
 C,L,R=actual();z=json.load(open(sys.argv[1]));print(json.dumps(verify(C,192,L,R,z['pairCertificates']+z.get('transversalCertificates',[]))))
