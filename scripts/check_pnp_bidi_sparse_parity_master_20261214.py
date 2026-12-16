# Sparse parity master, exact row conflict activation. No solver UNSAT promotion.
import ctypes as ct,itertools,json,sys,time,random
from check_pnp_bidi_parity_predecessor_20261214 import actual,verify,ids
from check_pnp_bidi_adaptive_lifted_master_20261214 import SAT

def solve(C,n,B,mode,guards=(),limit=10000000,seconds=12,cap=193):
 t=time.monotonic();s=SAT(len(C));post=[[j for j,c in enumerate(C) if r in c] for r in range(n)];O=set(range(len(C)))-set(B);pairs=set();active=set();events=[];clock=0;checks=0;best=None;W=None;status='UNKNOWN';reason='';initial=0;added=0;xorNodes=0
 f=ct.CDLL('libz3.so.4').Z3_mk_xor;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p]*3
 def conflict(j,k):
  q=tuple(sorted((j,k)))
  if q not in pairs:pairs.add(q);s.add([(j,False),(k,False)])
 for p in post:
  a=[s.x[j] for j in p];xorNodes+=max(0,len(a)-1)
  if not a:s.add([])
  else:
   while len(a)>1:a=[f(s.c,a[i],a[i+1]) if i+1<len(a) else a[i] for i in range(0,len(a),2)]
   s.assert_(s.c,s.s,a[0])
  for j,k in itertools.combinations([j for j in p if j in O],2):conflict(j,k)
 initial=len(pairs)
 for g in guards:s.add([(abs(l)-1,l>0) for l in g])
 if mode=='weight':
  lib=ct.CDLL('libz3.so.4');f=lib.Z3_mk_atmost;f.restype=ct.c_void_p;f.argtypes=[ct.c_void_p,ct.c_uint,ct.POINTER(ct.c_void_p),ct.c_uint];s.assert_(s.c,s.s,f(s.c,len(C),(ct.c_void_p*len(C))(*s.x),n//3))
 try:
  while checks<cap and clock<limit and time.monotonic()-t<seconds:
   r,y,clock,_,reason=s.check(limit-clock,max(1,int((seconds-(time.monotonic()-t))*1000)));checks+=1
   if r!=1:status='UNSAT_UNVERIFIED' if r==-1 else 'UNKNOWN';break
   Y=set(y);counts=[len(Y.intersection(p)) for p in post];assert all(a%2==1 for a in counts);excess=sum(a-1 for a in counts);best=excess if best is None else min(best,excess)
   if not excess:assert verify(C,n,y);W=y;status='WITNESS';break
   assert mode!='weight';r=min((r for r,a in enumerate(counts) if a>1),key=lambda r:(-counts[r],len(post[r]),r));before=len(pairs)
   if mode=='pair':conflict(*sorted(Y.intersection(post[r]))[:2])
   else:
    assert r not in active;active.add(r)
    for j,k in itertools.combinations(post[r],2):conflict(j,k)
   assert len(pairs)>before;added+=len(pairs)-before;events.append(dict(candidate=y,row=r,excess=excess,added=len(pairs)-before))
  else:reason='outer cap'
 finally:s.close()
 return dict(status=status,mode=mode,reason=reason,witness=W,bestExcess=best,checks=checks,rlimit=clock,initialConflicts=initial,addedConflicts=added,xorNodes=xorNodes,guardClauses=len(guards),events=events,seconds=time.monotonic()-t)
if __name__=='__main__':
 C,B,G=actual();mode=sys.argv[1];print(json.dumps(solve(C,192,B,mode.split('-')[0],G if mode.endswith('-guard') else ())))
