from fractions import Fraction as F
from itertools import product, permutations, combinations
from collections import deque, Counter
from random import Random
from math import sqrt, log

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def sub(a,b): return add(a,neg(b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def scale(a,s): return tuple(x*s for x in a)
# actual A2^3 weights scaled by 3
w=[tuple(3*(i==j)-1 for i in range(3)) for j in range(3)]
z=(0,0,0)
roots=set()
for b in range(3):
 for i,j in permutations(range(3),2):
  a=[z]*3;a[b]=sub(w[i],w[j]);roots.add(sum(a,()))
for a,b,c in product(w,repeat=3):
 roots.add(a+b+c);roots.add(neg(a+b+c))
weights=set()
for b in range(3):
 for i,j in product(range(3),repeat=2):
  a=[z]*3;a[b]=w[i];a[(b+1)%3]=neg(w[j]);weights.add(sum(a,()))
assert len(weights)==27 and len(roots)==72
for v in weights:
 assert dot(v,v)==12
 for r in roots:
  assert dot(v,r) in (-9,0,9)
  assert sub(v,scale(r,dot(v,r)//9)) in weights
neighbors={v:{u for u in weights if sub(u,v) in roots} for v in weights}
for v,u in combinations(weights,2):
 assert len(neighbors[v])==16
 assert len(neighbors[v]&neighbors[u])==(10 if u in neighbors[v] else 8)
 if u not in neighbors[v]: assert neg(add(v,u)) in weights
triples=[t for t in combinations(weights,3) if add(add(t[0],t[1]),t[2])==(0,)*9]
assert len(triples)==45 and set(Counter(v for t in triples for v in t).values())=={5}
print('root_weight_reflections',len(roots)*len(weights),'weight_pairs',351,'weight_triples',2925,'zero_sum_triples',45)
# D chart W(u,v)=(-v,u-v), residue u+v mod3
D=lambda c:(c[0]+c[1],-c[0]+2*c[1])
def div(c):
 a,b=2*c[0]-c[1],c[0]+c[1];assert a%3==b%3==0;return a//3,b//3

def step(c,a,b):
 u,v=c[0]+a+b,c[1];d=(u+v+1)%3-1
 return d,div((u-d,v))
seen={(0,0)};pending=deque(seen)
while pending:
 c=pending.popleft()
 for a,b in product(range(-1,2),repeat=2):
  d,e=step(c,a,b);assert add((d,0),D(e))==add(c,(a+b,0))
  if e not in seen:seen.add(e);pending.append(e)
assert len(seen)==13
# reconstruct actual words modulo D^n, including tail
rng=Random(62)
for n in range(1,13):
 for _ in range(100):
  a=[rng.randrange(-1,2) for _ in range(n)];b=[rng.randrange(-1,2) for _ in range(n)];c=(0,0);out=[]
  for x,y in zip(a,b):d,c=step(c,x,y);out.append(d)
  def evalword(s,tail=(0,0)):
   for d in reversed(s):tail=add((d,0),D(tail))
   return tail
  assert add(evalword(a),evalword(b))==evalword(out,c)
print('carry_states',sorted(seen),'transitions',len(seen)*9,'word_checks',1200)
# NS exact discrete optimization bound with energy cells and allocation masses.
# Exhaustive binary sign parcels aren't enough for harmonic objective; enumerate fractions 0,1/2,1.
count=0
for n in range(1,8):
 for hr in [F(0),F(1,4),F(1)]:
  h=[hr+F(2*i+1,2*n) for i in range(n)]
  for f in product([F(0),F(1,2),F(1)],repeat=n):
   p=sum(f)/n;A=sum(x*y for x,y in zip(h,f))/n;W=sum(h)/n
   actual=sum(x*y*(1-y) for x,y in zip(h,f))/n
   # exact weighted Jensen and relaxed Cauchy
   assert actual<=A*(W-A)/W
   assert actual<=W/4-(p-F(1,2))**2/(sum(1/x for x in h)/n)
   count+=1
print('allocation_controls',count)
# PNP: affine hull of vector labels, exact finite field F2 span (3 bits)
def span(gs):
 S={0}
 for g in gs:S|={x^g for x in S}
 return S
count=0;strict=0
for n in range(1,7):
 for _ in range(100):
  labels={(i,j):set(rng.sample(range(8),rng.randrange(1,4))) for i in range(n) for j in range(n) if i==j or rng.random()<.45}
  ref=[min(labels[i,i]) for i in range(n)];base=0
  for w0 in ref:base^=w0
  reach=[{i} for i in range(n)]
  for i,j in labels:reach[i].add(j)
  for k in range(n):
   for i in range(n):
    if k in reach[i]:reach[i]|=reach[k]
  potential={};gs=[]
  for root in range(n):
   if root in potential:continue
   potential[root]=0;todo=[root]
   while todo:
    i=todo.pop()
    for j in range(n):
     if (i,j) in labels and i in reach[j] and j not in potential:
      potential[j]=potential[i]^min(labels[i,j])^ref[i];todo.append(j)
  for (i,j),ls in labels.items():
   if i in reach[j]:gs.extend(v^ref[i]^potential[i]^potential[j] for v in ls)
  predicted={base^v for v in span(gs)}
  actual=set()
  for perm in permutations(range(n)):
   if all((i,j) in labels for i,j in enumerate(perm)):
    s={0}
    for i,j in enumerate(perm):s={a^b for a in s for b in labels[i,j]}
    actual|=s
  assert predicted=={base^v for v in span(x^base for x in actual)}
  strict+=predicted!=actual;count+=1
print('matching_affine_controls',count,'strict_affine_relaxations',strict)
