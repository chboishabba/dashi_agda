"""Integer-only independent verifier for the tight-window and full replay certificates."""
from pathlib import Path
import hashlib,json
if not __debug__: raise RuntimeError("certificate assertions must be enabled")
P=Path(__file__).parent/'fixtures'
b=(P/'jmd_monster_prime_exponents.txt').read_bytes();assert hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()=='d20fe421f66f2d6feea606619971d73181ba35c0'
s=b.decode().strip();rows=[tuple(int(s[i+j:i+j+2]) for j in range(0,30,2)) for i in range(0,len(s),30)];U=list(dict.fromkeys(rows));R=list(map(sum,U));assert len(rows)==194 and len(U)==170
cert=json.loads((P/'jmd_monster_window_dual_tight.json').read_text())
assert set(cert)=={'21','22'}
for rr,rec in cert.items():
 lo=int(rr);assert len(rec)==1
 ids,D,p,cliques,chosen=rec[0];assert not cliques and ids==[i for i,r in enumerate(R) if r>=lo] and len(ids)==len(p) and isinstance(D,int) and D>0 and all(isinstance(x,int) and x>=0 for x in p)
 T=[U[i] for i in ids];F={};price={}
 def gen(j,g,m,z):
  for i in range(j,len(T)):
   q=T[i] if m is None else tuple(map(min,zip(m,T[i])));r=sum(q)
   if r>=lo:
    h=g|(1<<i);F[h]=r-lo+1;price[h]=z+p[i];gen(i+1,h,q,z+p[i])
 gen(0,0,None,0);reward={};splits=0;total=sum(p);cap=total//D;budget=total-D*cap;tight=admitted=0
 for g in sorted(F,key=int.bit_count):
  if g.bit_count()==1:reward[g]=0;continue
  a=(g-1)&g;bit=g&-g;best=0
  while a:
   if a&bit:splits+=1;best=max(best,reward[a]+reward[g^a])
   a=(a-1)&g
  reward[g]=F[g]+best;delta=price[g]-D*reward[g];assert delta>=0
  tight+=delta==0;admitted+=delta<=budget
 used=0;saving=0
 for g in map(int,chosen):
  assert g in F and g.bit_count()>1 and not used&g;used|=g;saving+=reward[g]
 assert saving==cap
 base=sum(R[i]-lo+1 for i in ids);assert base-cap=={21:722,22:670}[lo]
 print(dict(lo=lo,groups=len(F),splits=splits,base=base,cap=cap,slack=budget,tight=tight,admitted=admitted,exact=base-cap),flush=True)
words=(P/'jmd_monster_boundary_paths.txt').read_text().splitlines();assert len(words)==194;parents={}
for w,t in zip(words,rows):
 v=(0,)*15
 for c in w:
  j='0123456789abcde'.index(c);q=list(v);q[j]+=1;q=tuple(q);assert q not in parents or parents[q]==v;parents[q]=v;v=q
 assert v==t
assert len(parents)==1169
print('replay',len(parents),len(rows),flush=True)
