from itertools import product
from collections import Counter
from functools import lru_cache
import hashlib

def B(z):
 a,b=z; return a+b,-a+2*b

def A(z):
 a,b=z; return -b,a-b

def split(z):
 a,b=z; d=(a+b+1)%3-1; x,y=2*(a-d)-b,a-d+b
 assert x%3==y%3==0
 return d,(x//3,y//3)

def digits(z,n):
 ds=[]
 for _ in range(n):
  d,z=split(z);ds.append(d)
 return tuple(ds)

def decode(ds):
 z=(0,0)
 for d in reversed(ds):
  a,b=B(z);z=(a+d,b)
 return z

START=((0,0),(0,0))
def advance(c,d):
 p,q=c;a,cp=split((p[0],p[1]+d));b,cq=split((q[0]-d,q[1]-d))
 return (abs(d),abs(a),abs(b)),(cp,cq)

def word(ds):
 c=START; out=[]
 for d in ds:
  o,c=advance(c,d);out.append(o)
 return tuple(out)

@lru_cache(None)
def edges(s):
 out={}
 for c in s:
  for d in (-1,0,1):
   o,t=advance(c,d);out.setdefault(o,set()).add(t)
 return tuple((o,frozenset(t)) for o,t in sorted(out.items()))
S0=frozenset([START])

def table(n):
 ss=[S0]
 for s in ss:
  for _,t in edges(s):
   if t not in ss:ss.append(t)
 cs={c for s in ss for c in s}
 assert len(cs)==21 and len(ss)==11
 tab=[{s:1 for s in ss}]
 for _ in range(n):tab.append({s:sum(tab[-1][t] for _,t in edges(s)) for s in ss})
 return tab

def rank(w,tab):
 s=S0;r=0
 for i,o in enumerate(w):
  for a,t in edges(s):
   if a<o:r+=tab[len(w)-i-1][t]
   elif a==o:s=t;break
   else:raise ValueError('invalid word')
  else:raise ValueError('invalid word')
 return r

def unrank(n,r,tab):
 if not 0<=r<tab[n][S0]:raise ValueError('rank out of range')
 s=S0;w=[]
 for i in range(n):
  for o,t in edges(s):
   k=tab[n-i-1][t]
   if r<k:w.append(o);s=t;break
   r-=k
  else:raise AssertionError('invalid count table')
 return tuple(w)

def suffix(w):
 # Only reachable states; terminal carries do not matter mod lambda^n.
 states=[{START}]
 for o in w:
  states.append({t for c in states[-1] for d in (-1,0,1) for a,t in [advance(c,d)] if a==o})
  if not states[-1]:raise ValueError('invalid word')
 counts=[None]*len(states);counts[-1]={c:1 for c in states[-1]}
 for i in reversed(range(len(w))):
  counts[i]={c:sum(counts[i+1].get(t,0) for d in (-1,0,1) for a,t in [advance(c,d)] if a==w[i]) for c in states[i]}
 return counts

def residual_rank(ds,w,counts):
 c=START;r=0
 for i,d in enumerate(ds):
  for v in (-1,0,1):
   a,t=advance(c,v)
   if v<d and a==w[i]:r+=counts[i+1].get(t,0)
   if v==d:
    if a!=w[i] or not counts[i+1].get(t,0):raise ValueError('wrong fibre')
    c=t;break
 return r

def reopen(w,r,counts):
 if not 0<=r<counts[0][START]:raise ValueError('residual out of range')
 c=START;ds=[]
 for i,o in enumerate(w):
  for d in (-1,0,1):
   a,t=advance(c,d); k=counts[i+1].get(t,0) if a==o else 0
   if r<k:ds.append(d);c=t;break
   r-=k
  else:raise AssertionError('invalid fibre table')
 return tuple(ds)

def run():
 tab=table(128); total=classes=0
 for n in range(1,10):
  buckets={}
  for ds in product((-1,0,1),repeat=n):
   w=word(ds); z=decode(ds)
   assert w==tuple(zip(tuple(map(abs,ds)),tuple(map(abs,digits(A(z),n))),tuple(map(abs,digits(A(A(z)),n)))))
   buckets.setdefault(w,[]).append(ds)
  assert len(buckets)==tab[n][S0]
  for r,(w,ss) in enumerate(sorted(buckets.items())):
   assert rank(w,tab)==r and unrank(n,r,tab)==w
   cnt=suffix(w);assert cnt[0][START]==len(ss)
   for j,ds in enumerate(ss):
    assert residual_rank(ds,w,cnt)==j and reopen(w,j,cnt)==ds
    total+=1
   classes+=1
  print(n,len(buckets),dict(sorted(Counter(map(len,buckets.values())).items())))
 for n in (30,64,128):
  k=tab[n][S0]
  for r in (0,1,k//2,k-2,k-1):
   w=unrank(n,r,tab);assert rank(w,tab)==r
   cnt=suffix(w)
   for j in (0,cnt[0][START]-1):
    ds=reopen(w,j,cnt);assert word(ds)==w and residual_rank(ds,w,cnt)==j
  print('depth',n,'count',k,'rank bits',(k-1).bit_length())
 for f,args in ((unrank,(9,-1,tab)),(unrank,(9,tab[9][S0],tab)),(reopen,(word((0,)),1,suffix(word((0,)))))):
  try:f(*args)
  except ValueError:pass
  else:raise AssertionError('invalid rank accepted')
 print('PASS',total,'fine roundtrips',classes,'class roundtrips; 3 invalid controls')
if __name__=='__main__':run()
