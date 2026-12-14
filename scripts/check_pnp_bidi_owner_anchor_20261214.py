# Johl Brown / DASHI; ChatGPT-assisted. Classical GF(2) elimination and
# Boolean exact-cover encoding. Cross-pollination: #1597 FR2/FR3 (exact
# anchor reopening with separate admissibility); not a new SAT theorem.
import ctypes as ct, itertools, json, random, sys, time
from pathlib import Path
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT, actual
P=Path(__file__).resolve().parent

def ids(b):
 while b:
  q=b&-b; yield q.bit_length()-1; b^=q

def mask(a):return sum(1<<j for j in set(a))
def original(C,n,Y):
 if len(Y)!=len(set(Y)) or any(j<0 or j>=len(C) for j in Y):return False
 rows=[r for j in Y for r in C[j]]
 return len(rows)==n and len(set(rows))==n and set(rows)==set(range(n))

class Anchor:
 def __init__(self,C,n,X):
  assert len(set(X))==len(X) and all(0<=j<len(C) for j in X)
  assert all(len(c)==3 and len(set(c))==3 and all(0<=r<n for r in c) for c in C)
  self.C=C;self.n=n;self.X=list(X);self.owner=[-1]*n
  for j in X:
   for r in C[j]:assert self.owner[r]<0;self.owner[r]=j
  self.ext=[j for j in range(len(C)) if j not in set(X)];self.index={j:i for i,j in enumerate(self.ext)}
  self.post=[[] for r in range(n)]
  for i,j in enumerate(self.ext):
   for r in C[j]:self.post[r].append(i)
  self.rows=[mask(p) for p in self.post];self.holes=[r for r in range(n) if self.owner[r]<0]
  # Exact on pairwise disjoint exterior sections: two equality equations per incumbent, one unit per hole.
  self.eq=[(self.rows[r],1,('hole',r)) for r in self.holes]
  for j in X:
   a,b,c=C[j];self.eq.extend([(self.rows[a]^self.rows[b],0,('owner',j,a,b)),(self.rows[a]^self.rows[c],0,('owner',j,a,c))])
  self.basis={};self.independent=[];self.relations=[];self.inconsistent=False;self.xors=0
  for i,(v,b,_) in enumerate(self.eq):
   provenance=1<<i
   while v:
    p=v.bit_length()-1
    if p not in self.basis:
     self.basis[p]=(v,b,provenance);self.independent.append(i);break
    w,c,t=self.basis[p];v^=w;b^=c;provenance^=t;self.xors+=1
   else:
    self.relations.append((provenance,b))
    self.inconsistent|=bool(b)
  # Independently reconstruct row combinations from original equations.
  for p,(v,b,t) in self.basis.items():
   assert p==v.bit_length()-1 and self.combine(t)==(v,b)
  for t,b in self.relations:assert self.combine(t)==(0,b)
 def gain_normal(self):
  # Optimize only the representation, never the admissible set.
  anchors=[self.C[j][0] for j in self.X];w=[1]*len(self.ext)
  for r in anchors:
   for j in self.post[r]:w[j]-=1
  before=sum(map(abs,w));passes=0;updates=0;work=0
  while True:
   changes=0;passes+=1
   for i,j in enumerate(self.X):
    r=anchors[i];best=r;delta=0
    for q in self.C[j]:
     if q==r:continue
     v={k:0 for k in self.post[r]+self.post[q]}
     for k in self.post[r]:v[k]+=1
     for k in self.post[q]:v[k]-=1
     work+=len(v);d=sum(abs(w[k]+z)-abs(w[k]) for k,z in v.items())
     if d<delta:best=q;delta=d
    if best!=r:
     for k in self.post[r]:w[k]+=1
     for k in self.post[best]:w[k]-=1
     anchors[i]=best;changes+=1;updates+=1
   if not changes:break
  assert w==[1-sum(r in self.C[j] for r in anchors) for j in self.ext]
  assert sum(map(abs,w))<=before
  return anchors,w,dict(initialL1=before,optimizedL1=sum(map(abs,w)),nonzero=sum(v!=0 for v in w),passes=passes,updates=updates,localChecks=work)
 def combine(self,t):
  v=b=0
  for i in ids(t):q,c,_=self.eq[i];v^=q;b^=c
  return v,b
 def reopen(self,free):
  assert not self.inconsistent and not any(free>>p&1 for p in self.basis) and free>>len(self.ext)==0
  for p,(v,b,_) in sorted(self.basis.items()):
   if ((v&free).bit_count()&1)!=b:free|=1<<p
  assert all(((v&free).bit_count()&1)==b for v,b,_ in self.eq)
  return free
 def lift(self,y):
  Y=[self.ext[i] for i in ids(y)];paid=set()
  for j in Y:
   if paid.intersection(self.C[j]):return None
   paid.update(self.C[j])
  if any(r not in paid for r in self.holes):return None
  for j in self.X:
   k=sum(r in paid for r in self.C[j])
   if k not in (0,3):return None
   if k==0:Y.append(j)
  assert original(self.C,self.n,Y);return Y
 def cut(self,Y):
  # Remove all neutral overlap components. Full cover Y and incumbent X;
  # components with no incumbent holes have equal introduced/removed counts.
  X=set(self.X);Y=set(Y);D=X^Y;adj={j:set() for j in D};posts=[[] for _ in range(self.n)]
  for j in D:
   for r in self.C[j]:posts[r].append(j)
  for p in posts:
   for j in p:adj[j].update(p)
  seen=set();new=set(X&Y);comps=[]
  for j in sorted(D):
   if j in seen:continue
   todo=[j];seen.add(j);a=set()
   for k in todo:
    a.add(k)
    for h in adj[k]-seen:seen.add(h);todo.append(h)
   H=set(self.holes)&{r for k in a for r in self.C[k]};removed=a&X;introduced=a&Y
   assert 3*(len(introduced)-len(removed))==len(H)
   new.update(introduced if H else removed);comps.append(dict(removed=sorted(removed),introduced=sorted(introduced),holes=sorted(H)))
  assert original(self.C,self.n,list(new));return sorted(new),comps

def solve(C,n,X,mode,limit,timeout,proofs=()):
 t=time.monotonic();a=Anchor(C,n,X);m=len(a.ext);gain=mode.endswith('-gain');base=mode.removesuffix('-gain');full=base=='direct';flags=base=='anchor-fabric';sat=SAT(len(C) if full else m+(len(X) if flags else 0));clauses=0;literal=0;xorArcs=0
 def add(l):
  nonlocal clauses,literal
  sat.add(l);clauses+=1;literal+=len(l)
 def xor(v,b):
  nonlocal xorArcs,clauses
  z=sat.api
  if 'mk_xor' not in z:
   lib=ct.CDLL('libz3.so.4');f=lib.Z3_mk_xor;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p]*3;z['mk_xor']=f
  terms=[sat.x[i] for i in ids(v)]
  if not terms:
   if b:add([])
   return
  # Balanced tree avoids a long nested left-associated AST.
  while len(terms)>1:
   terms=[z['mk_xor'](sat.c,terms[i],terms[i+1]) if i+1<len(terms) else terms[i] for i in range(0,len(terms),2)]
  # Each nonempty XOR has exactly popcount(v)-1 binary nodes before simplification.
  xorArcs+=v.bit_count()-1
  e=terms[0] if b else z['mk_not'](sat.c,terms[0]);sat.assert_(sat.c,sat.s,e);clauses+=1
 post=[[j for j,c in enumerate(C) if r in c] for r in range(n)] if full else a.post
 for j,k in sorted({tuple(sorted(q)) for p in post for q in itertools.combinations(p,2)}):add([(j,False),(k,False)])
 if full:
  for p in post:add([(j,True) for j in p])
 elif base in ('parity','basis'):
  if a.inconsistent:add([])
  else:
   for i in range(len(a.eq)) if base=='parity' else a.independent:
    v,b,_=a.eq[i];xor(v,b)
 else:
  for r in a.holes:add([(j,True) for j in post[r]])
  if flags:
   # Owner variable means original incumbent is RETAINED. Exact anchor complement.
   flag={j:m+i for i,j in enumerate(X)}
   for j in X:
    for r in C[j]:
     add([(flag[j],True)]+[(k,True) for k in post[r]])
     for k in post[r]:add([(flag[j],False),(k,False)])
   for E in proofs:add([(flag[j] if j in flag else a.index[j],True) for j in E])
  else:
   # All three row occupancy indicators equal: two bidirectional OR equalities.
   for j in X:
    r,s,u=C[j]
    for v,w in ((r,s),(s,r),(r,u),(u,r)):
     for k in post[v]:add([(k,False)]+[(h,True) for h in post[w]])
 normal=None
 if gain:
  anchors,w,normal=a.gain_normal();normal['anchors']=anchors;normal['coefficients']=w
  # For valid exterior sections, selected count minus removed owner count = holes/3.
  # Convert negative coefficients to positive weights of complemented literals.
  if len(a.holes)%3:add([])
  else:
   terms=[];coef=[];rhs=len(a.holes)//3
   for j,c in enumerate(w):
    if c>0:terms.append(sat.x[j]);coef.append(c)
    if c<0:terms.append(sat.nx[j]);coef.append(-c);rhs-=c
   if not terms:
    if rhs:add([])
   else:
    lib=ct.CDLL('libz3.so.4');f=lib.Z3_mk_pbeq;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p,ct.c_uint,ct.POINTER(ct.c_void_p),ct.POINTER(ct.c_int),ct.c_int]
    e=f(sat.c,len(terms),(ct.c_void_p*len(terms))(*terms),(ct.c_int*len(terms))(*coef),rhs);sat.assert_(sat.c,sat.s,e);clauses+=1
 try:
  res,y,clock,stat,why=sat.check(limit,timeout)
  W=None;rooted=None;components=[]
  if res==1:
   if full:W=y
   else:
    ey=mask(j for j in y if j<m);W=a.lift(ey);assert W is not None
    if flags:assert set(j for i,j in enumerate(X) if m+i in y)==set(X)&set(W)
   assert original(C,n,W);rooted,components=a.cut(W)
  return dict(mode=mode,status='WITNESS' if res==1 else 'UNSAT_UNVERIFIED' if res==-1 else 'UNKNOWN',witness=W,rooted=rooted,components=components,rlimit=clock,reason=why,seconds=time.monotonic()-t,variables=len(sat.x),clauses=clauses,clauseLiterals=literal,xorArcs=xorArcs,proofClauses=len(proofs) if flags else 0,rank=len(a.basis),free=m-len(a.basis),equations=len(a.eq),inconsistent=a.inconsistent,eliminationXors=a.xors,gainNormal=normal)
 finally:sat.close()

def test():
 rng=random.Random(1597);T=dict(sources=0,exteriorSubsets=0,originalSubsets=0,affineReopens=0,validExterior=0,validOriginal=0,rooted=0,oracleChecks=0)
 for _ in range(200):
  n=rng.choice([3,6,9,12]);m=rng.randrange(1,12);C=[rng.sample(range(n),3) for j in range(m)];X=[];paid=set()
  for j in range(m):
   if rng.randrange(2) and not paid.intersection(C[j]):X.append(j);paid.update(C[j])
  a=Anchor(C,n,X);aa,ww,stats=a.gain_normal();covers=set()
  for b in range(1<<m):
   T['originalSubsets']+=1;Y=list(ids(b))
   if original(C,n,Y):covers.add(tuple(Y));T['validOriginal']+=1
  lifts=set()
  for y in range(1<<len(a.ext)):
   T['exteriorSubsets']+=1;ey=[a.ext[i] for i in ids(y)];rs=[r for j in ey for r in C[j]];disj=len(rs)==len(set(rs));eq=all((v&y).bit_count()%2==b for v,b,_ in a.eq)
   W=a.lift(y);assert bool(W is not None)==(disj and eq)
   if eq:
    assert not a.inconsistent;free=y&~mask(a.basis);assert a.reopen(free)==y;T['affineReopens']+=1
   if W is not None:
    assert sum(ww[i] for i in ids(y))*3==len(a.holes);T['validExterior']+=1;lifts.add(tuple(sorted(W)));rooted,comps=a.cut(W);assert len(rooted)>=len(X) and original(C,n,rooted);T['rooted']+=1
  assert lifts==covers
  for mode in ('direct','anchor','parity','basis','anchor-fabric','anchor-gain','parity-gain','anchor-fabric-gain'):
   z=solve(C,n,X,mode,1000000,2000,[[j for j,c in enumerate(C) if r in c] for r in range(n)]);assert z['status']==('WITNESS' if covers else 'UNSAT_UNVERIFIED'),z;T['oracleChecks']+=1
  T['sources']+=1
 return T
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(test()))
 else:
  C,L,R=actual();mode=sys.argv[1];proofs=[]
  if mode.startswith('anchor-fabric'):
   f=json.load(open(sys.argv[4]));z=json.load(open(sys.argv[5]));idx=sorted({i for e in z['events'] for i in e['proofIndices']});proofs=[f['frontier'][i]['exterior'] for i in idx]
  print(json.dumps(solve(C,192,L,mode,int(sys.argv[2]),int(sys.argv[3]),proofs)))
