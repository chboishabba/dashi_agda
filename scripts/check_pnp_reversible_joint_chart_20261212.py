import random,itertools
class Chart:
 def __init__(self,A):
  self.A=A; self.n=len(A); self.R=len(A[0]); n=self.n
  self.parent=list(range(n));self.par=[0]*n;self.size=[1]*n;self.dom=[3]*n
  self.m=[{r:(0,v) for r,v in enumerate(a) if v} for a in A];self.j=[];self.moves=0
  self.p=[0]*self.R;self.h=[sum(a[r] for a in A) for r in range(self.R)]
 def put(self,o,k,v):
  old=o[k] if not isinstance(o,dict) or k in o else None
  self.j.append((o,k,old));o[k]=v
 def rollback(self,t):
  while len(self.j)>t:
   o,k,v=self.j.pop()
   if v is None:del o[k]
   else:o[k]=v
 def root(self,x):
  p=0
  while self.parent[x]!=x:p^=self.par[x];x=self.parent[x]
  return x,p
 def bounds(self,a,d):
  vals=[a[i] for i in range(2) if d>>i&1];return min(vals),max(vals)
 def delta(self,r,a,d,s):
  p,h=self.bounds(a,d);self.put(self.p,r,self.p[r]+s*p);self.put(self.h,r,self.h[r]+s*h)
 def fix(self,x,b):
  g,p=self.root(x);d=self.dom[g]&(1<<(b^p))
  if not d:return False
  if d!=self.dom[g]:
   for r,a in self.m[g].items():self.delta(r,a,self.dom[g],-1);self.delta(r,a,d,1)
   self.put(self.dom,g,d)
  return True
 def merge(self,x,y,b):
  g,p=self.root(x);h,q=self.root(y);e=b^p^q
  if g==h:return e==0
  if self.size[g]<self.size[h]:g,h=h,g
  old=self.dom[g];other=self.dom[h];d=old & (other if e==0 else ((other&1)<<1)|((other&2)>>1))
  if not d:return False
  new={};self.moves+=len(self.m[h])
  for r,a in self.m[h].items():
   c=self.m[g].get(r,(0,0));v=(c[0]+a[e],c[1]+a[1^e]);new[r]=v
   for i in range(2):
    if v[i]>1:d &= ~(1<<i)
  if not d:return False
  # If the receiver becomes fixed, update its other postings exactly once.
  if d!=old:
   for r,a in self.m[g].items():
    if r not in new:self.delta(r,a,old,-1);self.delta(r,a,d,1)
  for r,v in new.items():
   if r in self.m[g]:self.delta(r,self.m[g][r],old,-1)
   self.delta(r,self.m[h][r],other,-1);self.delta(r,v,d,1);self.put(self.m[g],r,v)
  self.put(self.dom,g,d);self.put(self.parent,h,g);self.put(self.par,h,e);self.put(self.size,g,self.size[g]+self.size[h]);return True
 def audit(self):
  m={g:{} for g in range(self.n) if self.parent[g]==g}
  for x,a in enumerate(self.A):
   g,p=self.root(x)
   for r,v in enumerate(a):
    if v:
     u=list(m[g].get(r,(0,0)));u[1^p]+=v;m[g][r]=tuple(u)
  assert all(m[g]==self.m[g] for g in m)
  for r in range(self.R):
   z=[self.bounds(a.get(r,(0,0)),self.dom[g]) for g,a in m.items()]
   assert (sum(t[0] for t in z),sum(t[1] for t in z))==(self.p[r],self.h[r])
  assert all(all(a[i]<=1 for a in self.m[g].values() for i in range(2) if self.dom[g]>>i&1) for g in m)
 def allows(self,bits):
  return all((self.dom[g]>>(bits[g])&1) and bits[x]==(bits[g]^p) for x in range(self.n) for g,p in [self.root(x)])
def main():
 rng=random.Random(166);checks=rolls=solutions=0
 for _ in range(1000):
  n=rng.randrange(2,9);R=rng.randrange(1,9);A=[[int(rng.random()<.3) for r in range(R)] for x in range(n)];C=Chart(A)
  allsol=[v for v in itertools.product(range(2),repeat=n) if all(sum(v[x]*A[x][r] for x in range(n))==1 for r in range(R))]
  def visit(sol,depth):
   nonlocal checks,rolls,solutions
   C.audit();assert [v for v in allsol if C.allows(v)]==sol;checks+=1;solutions+=len(sol)
   if depth==0:return
   for _ in range(2):
    x,y=rng.sample(range(n),2);b=rng.randrange(2);t=len(C.j)
    if rng.random()<.25: want=[v for v in sol if v[x]==b];ok=C.fix(x,b)
    else:want=[v for v in sol if v[x]^v[y]==b];ok=C.merge(x,y,b)
    if ok:visit(want,depth-1)
    else:assert not want
    C.rollback(t);C.audit();assert [v for v in allsol if C.allows(v)]==sol;rolls+=1
  visit(allsol,4)
 print('audited nodes',checks,'rollback checks',rolls,'solution occurrences',solutions)
 for n in [16,64,256,1024]:
  C=Chart([[int(x==r) for r in range(n)] for x in range(n)])
  for k in range(n.bit_length()-1):
   for x in range(0,n,2**(k+1)):assert C.merge(x,x+2**k,0)
  assert C.moves==n*(n.bit_length()-1)//2
  print(n,C.moves)
if __name__=='__main__':main()
