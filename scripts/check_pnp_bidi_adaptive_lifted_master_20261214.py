# Johl Brown / DASHI; ChatGPT-assisted. Adaptive lifted original-incidence master.
# Classical SAT constraint generation and Boolean implication path separation.
# No planted labels, no unverified UNSAT promotion. Requires libz3.
import ctypes as ct, json, time, itertools, sys, re, random, hashlib, subprocess
from pathlib import Path
P=Path(__file__).resolve().parent
class SAT:
 def __init__(self,m):
  z=ct.CDLL('libz3.so.4');ptr=ct.c_void_p;st=ct.c_char_p;self.ptr=ptr;self.api={}
  def api(name,ret,*args):
   f=getattr(z,'Z3_'+name);f.restype=ret;f.argtypes=args;self.api[name]=f;return f
  cfg=api('mk_config',ptr)();c=api('mk_context',ptr,ptr)(cfg);api('del_config',None,ptr)(cfg);self.c=c
  self.sym=api('mk_string_symbol',ptr,ptr,st);sort=api('mk_bool_sort',ptr,ptr)(c);mk=api('mk_const',ptr,ptr,ptr,ptr);self.x=[mk(c,self.sym(c,f'x{j}'.encode()),sort) for j in range(m)]
  neg=api('mk_not',ptr,ptr,ptr);self.nx=[neg(c,x) for x in self.x];self.disj=api('mk_or',ptr,ptr,ct.c_uint,ct.POINTER(ptr));self.false=api('mk_false',ptr,ptr)
  tac=api('mk_tactic',ptr,ptr,st)(c,b'sat');self.s=api('mk_solver_from_tactic',ptr,ptr,ptr)(c,tac);api('solver_inc_ref',None,ptr,ptr)(c,self.s)
  self.assert_=api('solver_assert',None,ptr,ptr,ptr);self.check_=api('solver_check',ct.c_int,ptr,ptr);self.params=api('mk_params',ptr,ptr)(c);api('params_inc_ref',None,ptr,ptr)(c,self.params);self.setu=api('params_set_uint',None,ptr,ptr,ptr,ct.c_uint);self.setp=api('solver_set_params',None,ptr,ptr,ptr);self.setu(c,self.params,self.sym(c,b'random_seed'),369)
  self.model=api('solver_get_model',ptr,ptr,ptr);self.eval=api('model_eval',ct.c_bool,ptr,ptr,ptr,ct.c_bool,ct.POINTER(ptr));self.bool=api('get_bool_value',ct.c_int,ptr,ptr);self.stats=api('solver_get_statistics',ptr,ptr,ptr);self.statstr=api('stats_to_string',st,ptr,ptr);self.reason=api('solver_get_reason_unknown',st,ptr,ptr);self.dec=api('solver_dec_ref',None,ptr,ptr);self.pdec=api('params_dec_ref',None,ptr,ptr);self.delete=api('del_context',None,ptr);self.count=0;self.last=0;self.missingClock=0
 def add(self,lits):
  v=[self.x[j] if s else self.nx[j] for j,s in lits];a=self.disj(self.c,len(v),(self.ptr*len(v))(*v)) if v else self.false(self.c);self.assert_(self.c,self.s,a);self.count+=1
 def check(self,limit,timeout):
  self.setu(self.c,self.params,self.sym(self.c,b'rlimit'),max(1,limit));self.setu(self.c,self.params,self.sym(self.c,b'timeout'),max(1,timeout));self.setp(self.c,self.s,self.params);res=self.check_(self.c,self.s)
  stat=self.statstr(self.c,self.stats(self.c,self.s)).decode();matches=re.findall(r'rlimit-count\s+(\d+)',stat)
  if matches:self.last=int(matches[-1])
  else:self.missingClock+=1
  Y=None
  if res==1:
   model=self.model(self.c,self.s);Y=[]
   for j,x in enumerate(self.x):
    v=self.ptr();assert self.eval(self.c,model,x,True,ct.byref(v));b=self.bool(self.c,v);assert b in (-1,1)
    if b==1:Y.append(j)
  return res,Y,self.last,stat,self.reason(self.c,self.s).decode() if res==0 else ''
 def close(self):self.dec(self.c,self.s);self.pdec(self.c,self.params);self.delete(self.c)

def bits(xs):return sum(1<<x for x in set(xs))
def ids(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b
class Phase:
 def __init__(self,C,n,L,R):
  self.C=C;self.n=n;self.L=list(L);self.R=[j for j in R if j not in L];self.O=self.L+self.R;self.os=set(self.O);self.g0=len(self.O);self.g1=self.g0+1;self.v=self.g1+1;self.left=[self.g0]*n;self.right=[self.g1]*n
  for X,side,offset,g in [(self.L,self.left,0,self.g0),(self.R,self.right,len(self.L),self.g1)]:
   for i,j in enumerate(X):
    for r in C[j]:assert side[r]==g;side[r]=offset+i
  self.edge_visits=0
 def separate(self,Y):
  # Return a signed row path (paid pins and unpaid reversals), or exact original lift.
  paid={r for j in Y if j not in self.os for r in self.C[j]};adj=[[] for _ in range(self.v)]
  for r,(l,h) in enumerate(zip(self.left,self.right)):
   adj[l].append((h,None))
   if r in paid:adj[l].append((self.g0,(r,1)));adj[self.g1].append((h,(r,1)))
   else:adj[h].append((l,(r,0)))
  q=[self.g1];prev={self.g1:None}
  for a in q:
   for b,label in adj[a]:
    self.edge_visits+=1
    if b not in prev:prev[b]=(a,label);q.append(b)
   if self.g0 in prev:break
  if self.g0 not in prev:return None,[j for j in Y if j not in self.os]+[j for i,j in enumerate(self.O) if (i in prev)==(i<len(self.L))]
  path=[];a=self.g0
  while a!=self.g1:
   b,label=prev[a];path.append([b,a,label]);a=b
  return list(reversed(path)),None

def solve(C,n,L,R,inventory,mode='adaptive',limit=10000000,seconds=15):
 start=time.monotonic();m=len(C);assert all(len(c)==len(set(c))==3 and all(0<=r<n for r in c) for c in C);post=[[j for j,c in enumerate(C) if r in c] for r in range(n)];postm=[bits(p) for p in post];phase=Phase(C,n,L,R);sat=SAT(m);activated=set();used=set();events=[];counts=dict(checks=0,rlimit=0,rowClauses=0,proofClauses=0,inventoryChecks=0,modelRows=0,pathRows=0,clauseLiterals=0,bestPacking=0);stat='';reason='';chosen=None;status='UNKNOWN'
 # Original at-most-one across all rows: all returned models are verified packings.
 pairs=set(tuple(sorted((j,k))) for p in post for j,k in itertools.combinations(p,2))
 for j,k in sorted(pairs):sat.add([(j,False),(k,False)])
 def row(r):
  assert r not in activated;activated.add(r);sat.add([(j,True) for j in post[r]]);counts['rowClauses']+=1;counts['clauseLiterals']+=len(post[r])
 if mode=='direct':
  for r in range(n):row(r)
 # Distinct source-global verified clauses sorted by size; input provenance carried separately.
 # Caller must verify inventory before interpreting any negative solver result.
 inv=sorted({bits(z['exterior']):i for i,z in enumerate(inventory)}.items(),key=lambda a:(a[0].bit_count(),a[0]));best=[]
 try:
  while counts['rlimit']<limit and time.monotonic()-start<seconds:
   res,Y,clock,stat,reason=sat.check(limit-counts['rlimit'],int(1000*(seconds-(time.monotonic()-start))));counts['checks']+=1
   assert clock>=counts['rlimit'];counts['rlimit']=clock
   if res!=1:status='MASTER_UNSAT_UNVERIFIED' if res==-1 else 'UNKNOWN';break
   ym=bits(Y);covered=[sum(j in Y for j in p) for p in post];counts['modelRows']+=n;assert max(covered,default=0)<=1 and all(covered[r] for r in activated)
   if len(Y)>len(best):best=Y.copy();counts['bestPacking']=len(best)
   if all(covered):status='WITNESS';chosen=Y;break
   path,W=phase.separate(Y)
   if W is not None:
    assert len(W)==len(set(W)) and all(sum(j in W for j in p)==1 for p in post);status='WITNESS';chosen=W;break
   labels=sorted({r for _,_,label in path if label is not None for r,b in [label]});counts['pathRows']+=len(labels)
   # Since model satisfies all at-most-one rows, path is impossible only if
   # at least one row label is unpaid and not already activated.
   missing=[r for r in labels if not covered[r]];assert missing and not(set(missing)&activated)
   addrows=[r for r in range(n) if not covered[r]] if mode=='allrows' else missing
   added=[]
   if mode=='fabric':
    # Pull one violated verified demand per iteration, not general pressure.
    for e,i in inv:
     counts['inventoryChecks']+=1
     if e in used or e&ym:continue
     used.add(e);sat.add([(j,True) for j in ids(e)]);counts['proofClauses']+=1;counts['clauseLiterals']+=e.bit_count();added.append(i);break
   for r in addrows:row(r)
   events.append(dict(candidate=Y,path=path,rows=addrows,proofIndices=added,rlimit=clock))
  else:reason='outer clock'
 finally:sat.close()
 counts['phaseEdgeVisits']=phase.edge_visits;counts['initialConflicts']=len(pairs);counts['totalClauses']=sat.count;counts['missingClockReads']=sat.missingClock
 return dict(mode=mode,status=status,witness=chosen,best=best,T=counts,seconds=time.monotonic()-start,reason=reason,statistics=stat,events=events,activated=sorted(activated))

def actual():
 if (P/'columns.json').exists():
  C=json.loads((P/'columns.json').read_text());L=json.loads((P/'incumbent.json').read_text());R=json.loads((P/'right.json').read_text())
 else:
  js="const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {}});if(!C)throw Error('source');console.log(JSON.stringify(C));"
  C=json.loads(subprocess.check_output(['node','-e',js],cwd=P));z=json.loads((P/'receipts/pnp_bidi_complementary_63_edges_20261214.json').read_text())['result'];L=z['L'];R=z['R']
 h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 return C,L,R
if __name__=='__main__':
 C,L,R=actual();mode=sys.argv[1];I=json.load(open(sys.argv[4]))['frontier'] if len(sys.argv)>4 else [];z=solve(C,192,L,R,I,mode,int(sys.argv[2]),float(sys.argv[3]));print(json.dumps(z))
