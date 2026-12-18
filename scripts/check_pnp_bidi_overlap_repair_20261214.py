# Exact retained-subset / added-section meet, original incidence, no planted advice.
# Cost exponential in initial section size, cubic in omitted additions at radius 3.
import itertools,json,time,sys,collections,random
from pathlib import Path
from check_pnp_bidi_quotient_support_20261214 import geometry,insert,reduce,bits,ids
P=Path(__file__).resolve().parent

def meet(C,n,X,B,Y,k=3):
 t=time.monotonic();_,M,_,_,forms,V,b=geometry(C,n,X);D={}
 for j in sorted(B):insert(V[j],1<<j,D)
 q,_=reduce(b,D);Q={j:reduce(V[j],D)[0] for j in range(len(C)) if j not in B};Y=sorted(Y);assert len(Y)==len(set(Y)) and set(Y)<=set(Q);v=0
 for j in Y:v^=Q[j]
 assert v==q
 # Every disjoint surviving subset has a unique traversal; its complementary debt is exact.
 by=collections.defaultdict(list);hist=collections.Counter();visits=0
 def visit(i,U,s,S):
  nonlocal visits
  visits+=1
  if i==len(Y):by[q^s].append((U,tuple(S)));hist[len(S)]+=1;return
  visit(i+1,U,s,S);j=Y[i]
  if not U&M[j]:visit(i+1,U|M[j],s^Q[j],S+[j])
 visit(0,0,0,[]);O=sorted(set(Q)-set(Y));scans=0;matches=0;disjointMatches=0;best=None;levels=[]
 for a in range(k+1):
  start=scans;mh=matches;dh=disjointMatches
  for J in itertools.combinations(O,a):
   scans+=1;s=0
   for j in J:s^=Q[j]
   if s not in by:continue
   for U,S in by[s]:
    matches+=1;U0=U
    for j in J:
     if U0&M[j]:break
     U0|=M[j]
    else:
     disjointMatches+=1;d=len(Y)-len(S)+len(J)
     if best is None or d<best['distance']:best=dict(distance=d,retained=list(S),added=list(J),candidate=sorted(S+J))
  levels.append(dict(additions=a,scans=scans-start,syndromeMatches=matches-mh,disjointMatches=disjointMatches-dh))
 edges=sum(bool(M[j]&M[l]) for j,l in itertools.combinations(Y,2));counts=collections.Counter(r for j in Y for r in C[j]);return dict(initial=Y,rank=len(D),quotient=len(forms)-len(D),overlapRows=sum(v>1 for v in counts.values()),overlapExcess=sum(v-1 for v in counts.values()),conflictEdges=edges,minRemovals=len(Y)-max(hist),maxIndependentSets=hist[max(hist)],independentSubsets=sum(hist.values()),distinctDebts=len(by),visits=visits,levels=levels,best=best,seconds=time.monotonic()-t)

def controls():
 rng=random.Random(369);T=dict(sources=0,subsets=0,comparisons=0)
 for _ in range(200):
  n=rng.choice([3,6,9]);C=[rng.sample(range(n),3) for j in range(rng.randrange(1,10))];B={j for j in range(len(C)) if rng.randrange(2)};X=[];*_,V,b=geometry(C,n,X);D={}
  for j in sorted(B):insert(V[j],1<<j,D)
  q,_=reduce(b,D);O=sorted(set(range(len(C)))-B);Q={j:reduce(V[j],D)[0] for j in O};feasible=[];aff=[]
  for mask in range(1<<len(O)):
   T['subsets']+=1;S={O[i] for i in ids(mask)};v=0
   for j in S:v^=Q[j]
   if v!=q:continue
   aff.append(S);rows=[r for j in S for r in C[j]]
   if len(rows)==len(set(rows)):feasible.append(S)
  if not aff:continue
  Y=rng.choice(aff);z=meet(C,n,X,B,Y,3);d=[len(Y^S) for S in feasible if len(S-Y)<=3];assert (None if not d else min(d))==(None if z['best'] is None else z['best']['distance']);T['comparisons']+=1;T['sources']+=1
 return T
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(controls()));sys.exit()
 C=json.loads((P/'columns.json').read_text());X=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text());Y=json.loads((P/'optimized.json').read_text())['events'][0]['add'];print(json.dumps(meet(C,192,X,set(X+R),Y,3)))
