# Johl Brown / DASHI; ChatGPT-assisted. Original two-origin phase cut receiver.
# Classical implication reachability, Tarjan SCC, compatible transversals,
# exact-cover branching. No witness advice, no general polynomial claim.
import json,sys,time,random,subprocess
from pathlib import Path
P=Path(__file__).resolve().parent
def bits(xs):return sum(1<<x for x in set(xs))
def ids(x):
 while x:
  b=x&-x;yield b.bit_length()-1;x^=b
def verify(C,n,Y):
 if len(Y)!=len(set(Y)) or any(j<0 or j>=len(C) for j in Y):return False
 rows=[0]*n
 for j in Y:
  for r in C[j]:rows[r]+=1
 return all(x==1 for x in rows)
def solve(C,n,L,R,cap=1000,joint=True,pair=False,scc=True,transversal=False,parallel=True):
 assert (not pair or joint) and (not transversal or pair)
 m=len(C);assert all(len(c)==len(set(c))==3 and all(0<=r<n for r in c) for c in C)
 for X in (L,R):
  assert len(X)==len(set(X)) and all(0<=j<m for j in X)
  rows=[r for j in X for r in C[j]];assert len(rows)==len(set(rows))
 L=list(L);R=[j for j in R if j not in L];O=L+R;g0=len(O);g1=g0+1;v=g1+1
 left=[g0]*n;right=[g1]*n
 for j in range(len(L)):
  for r in C[L[j]]:assert left[r]==g0;left[r]=j
 for j in range(len(L),len(O)):
  for r in C[O[j]]:assert right[r]==g1;right[r]=j
 ext=[j for j in range(m) if j not in set(O)];mask=[bits(c) for c in C];post=[bits(j for j in ext if r in C[j]) for r in range(n)];conf=[0]*m;zero=[0]*m;one=[0]*m
 for j in ext:
  conf[j]=post[C[j][0]]|post[C[j][1]]|post[C[j][2]];zero[j]=bits(left[r] for r in C[j])|1<<g0;one[j]=bits(right[r] for r in C[j])|1<<g1
 T=dict(nodes=0,rounds=0,closurePairs=0,candidateChecks=0,excluded=0,pathEdges=0,branchOptions=0,refused=0,memoHits=0,maxDepth=0,pairChecks=0,pairExcluded=0,extraPaths=0,sccVertices=0,sccEdges=0,sccUnions=0,transversalNodes=0,transversalChecks=0,transversalUnknown=0,transversalExcluded=0,parallelPaths=0);memo=set();cert=[];multi=[];start=time.monotonic()
 def graph(paid,A,complete=False):
  adj=[0]*v;labels={};alternates={}
  def edge(a,b,r=-1):
   adj[a]|=1<<b
   if (a,b) not in labels or r<0:labels[a,b]=r
   if r>=0:alternates.setdefault((a,b),[]).append(r)
  for r,(l,h) in enumerate(zip(left,right)):
   edge(l,h)
   if paid>>r&1:edge(l,g0);edge(g1,h)
   elif complete or not(post[r]&A):edge(h,l,r if post[r]&A else -1)
  return adj,labels,alternates
 def closure(adj):
  if scc:
   # Tarjan emits sink SCCs first.
   ind=[-1]*v;low=[0]*v;active=[False]*v;stack=[];reach=[0]*v;clock=0
   def visit(i):
    nonlocal clock
    ind[i]=low[i]=clock;clock+=1;stack.append(i);active[i]=True;T['sccVertices']+=1
    for j in ids(adj[i]):
     T['sccEdges']+=1
     if ind[j]<0:visit(j);low[i]=min(low[i],low[j])
     elif active[j]:low[i]=min(low[i],ind[j])
    if low[i]==ind[i]:
     comp=[];mask=0
     while True:
      j=stack.pop();active[j]=False;comp.append(j);mask|=1<<j
      if j==i:break
     out=mask
     for j in comp:
      for k in ids(adj[j]&~mask):
       assert reach[k];out|=reach[k];T['sccUnions']+=1
     for j in comp:reach[j]=out
   for i in range(v):
    if ind[i]<0:visit(i)
   return reach
  reach=[x|1<<i for i,x in enumerate(adj)]
  for k in range(v):
   b=1<<k;rr=reach[k]
   for i in range(v):
    if reach[i]&b:reach[i]|=rr
  T['closurePairs']+=v*v
  return reach
 def path(adj,labels):
  q=[g1];prev={g1:None}
  for a in q:
   for b in ids(adj[a]):
    T['pathEdges']+=1
    if b not in prev:prev[b]=a;q.append(b)
   if g0 in prev:break
  if g0 not in prev:return None,bits(prev)
  rs=set();b=g0
  while b!=g1:
   a=prev[b];r=labels[a,b]
   if r>=0:rs.add(r)
   b=a
  return rs,None
 def go(paid,A,Y):
  if T['nodes']>=cap:return 'UNKNOWN',None
  T['nodes']+=1;T['maxDepth']=max(T['maxDepth'],len(Y));key=(paid,A)
  if key in memo:T['memoHits']+=1;return 'REFUSED',None
  while True:
   T['rounds']+=1;adj,lab,_=graph(paid,A);rs,_=path(adj,lab)
   if rs is not None:T['refused']+=1;memo.add(key);return 'REFUSED',None
   if not joint:break
   reach=closure(adj);bad=0;positive={}
   for j in ids(A):
    T['candidateChecks']+=1;s=0
    for i in ids(one[j]):s|=reach[i]
    if s&zero[j]:bad|=1<<j
    else:positive[j]=s
   if bad:T['excluded']+=bad.bit_count();A&=~bad;continue
   if pair:
    full,labels,alternates=graph(paid,A,True);rr,_=path(full,labels)
    if rr is not None:
     D=bits(j for r in rr for j in ids(post[r]&A));domains=[D];paths={D:sorted(rr)}
     for (a,b),r in sorted(labels.items()):
      if r not in rr:continue
      if parallel:
       for r2 in alternates.get((a,b),[]):
        if r2==r:continue
        q=(rr-{r})|{r2};d=bits(j for row in q for j in ids(post[row]&A))
        if d not in domains:domains.append(d);paths[d]=sorted(q);T['parallelPaths']+=1
        if len(domains)>=8:break
      if len(domains)>=8:break
      g=full.copy();g[a]&=~(1<<b);q,_=path(g,labels)
      if q is None:continue
      d=bits(j for r in q for j in ids(post[r]&A))
      if d not in domains:domains.append(d);paths[d]=sorted(q);T['extraPaths']+=1
      if len(domains)>=8:break
     domains.sort(key=lambda d:(d.bit_count(),d))
     # Every completion hits every path. Remove an option only if it has no
     # disjoint phase-compatible partner on a second necessary path.
     for j in ids(domains[0]):
      for d in domains[1:]:
       ok=False
       for k in ids(d):
        T['pairChecks']+=1
        if j==k or (not(conf[j]>>k&1) and not((positive[j]|positive[k])&(zero[j]|zero[k]))):ok=True;break
       if not ok:
        bad|=1<<j;cert.append(dict(Y=Y.copy(),A=list(ids(A)),j=j,path1=paths[domains[0]],path2=paths[d]));break
     if bad:T['pairExcluded']+=bad.bit_count();A&=~bad;continue
     if transversal and len(domains)>2:
      # Exact bounded existence of a compatible transversal of all paths.
      # UNKNOWN is kept, never excluded.
      def support(j):
       used=0;memo_local=set()
       def rec(rem,avail):
        nonlocal used
        if used>=512:return None
        used+=1;T['transversalNodes']+=1
        if not rem:return True
        key=(rem,avail)
        if key in memo_local:return False
        d=min((domains[i]&avail for i in ids(rem)),key=int.bit_count)
        if not d:memo_local.add(key);return False
        for k in ids(d):
         nxt=0
         for h in ids(avail&~conf[k]):
          T['transversalChecks']+=1
          if not((positive[k]|positive[h])&(zero[k]|zero[h])):nxt|=1<<h
         z=rec(bits(i for i in ids(rem) if not(domains[i]>>k&1)),nxt)
         if z is not False:return z
        memo_local.add(key);return False
       avail=0
       for k in ids(A&~conf[j]):
        T['transversalChecks']+=1
        if not((positive[k]|positive[j])&(zero[k]|zero[j])):avail|=1<<k
       return rec(bits(i for i,d in enumerate(domains) if not(d>>j&1)),avail)
      for j in ids(domains[0]):
       z=support(j)
       if z is None:T['transversalUnknown']+=1
       elif not z:
        bad|=1<<j;multi.append(dict(Y=Y.copy(),A=list(ids(A)),j=j,paths=[paths[d] for d in domains]))
      if bad:T['transversalExcluded']+=bad.bit_count();A&=~bad;continue
     preferred=domains[0]
    else:preferred=None
   break
  adj,lab,_=graph(paid,A,True);rs,s=path(adj,lab)
  if rs is None:
   W=Y+[j for i,j in enumerate(O) if bool(s>>i&1)==(i<len(L))];assert verify(C,n,W);return 'WITNESS',W
  D=0
  for r in rs:D|=post[r]&A
  if pair and preferred is not None:D=preferred
  T['branchOptions']+=D.bit_count()
  for j in ids(D):
   status,W=go(paid|mask[j],A&~conf[j],Y+[j])
   if status!='REFUSED':return status,W
  T['refused']+=1;memo.add(key);return 'REFUSED',None
 status,W=go(0,bits(ext),[]);return dict(status=status,witness=W,T=T,seconds=time.monotonic()-start,origin=len(O),exterior=len(ext),joint=joint,pair=pair,cap=cap,scc=scc,transversal=transversal,parallel=parallel,pairCertificates=cert,transversalCertificates=multi)
def test():
 rng=random.Random(369175);T=dict(sources=0,subsets=0,oracleChecks=0,witnesses=0,refusals=0,zeroCaps=0,excluded=0,pairExcluded=0,transversalExcluded=0)
 for _ in range(300):
  n=rng.choice([3,6,9,12]);m=rng.randrange(1,13);C=[rng.sample(range(n),3) for j in range(m)]
  def packing():
   a=list(range(m));rng.shuffle(a);U=set();X=[]
   for j in a:
    if rng.randrange(2) and not U.intersection(C[j]):U.update(C[j]);X.append(j)
   return X
  L=packing();R=packing();exists=False
  for b in range(1<<m):
   T['subsets']+=1
   if verify(C,n,list(ids(b))):exists=True
  for joint,pair,multi in [(False,False,False),(True,False,False),(True,True,False),(True,True,True)]:
   z=solve(C,n,L,R,100000,joint,pair,True,multi);assert z['status']==('WITNESS' if exists else 'REFUSED'),(C,L,R,z);T['oracleChecks']+=1;T['witnesses']+=exists;T['refusals']+=not exists;T['excluded']+=z['T']['excluded'];T['pairExcluded']+=z['T']['pairExcluded'];T['transversalExcluded']+=z['T']['transversalExcluded'];assert solve(C,n,L,R,0,joint,pair,True,multi)['status']=='UNKNOWN';T['zeroCaps']+=1
  a=solve(C,n,L,R,100000,True,True,False);b=solve(C,n,L,R,100000,True,True,True);assert a['status']==b['status'] and a['witness']==b['witness'] and a['pairCertificates']==b['pairCertificates'];assert all(a['T'][k]==b['T'][k] for k in ('nodes','rounds','excluded','pairExcluded','pairChecks','extraPaths'));T['sources']+=1
 return T
def actual():
 # Generator emits only original incidence; no audit/planted origin callback.
 js="const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {}});if(!C)throw Error('source');console.log(JSON.stringify(C));"
 C=json.loads(subprocess.check_output(['node','-e',js],cwd=P))
 z=json.loads((P/'receipts/pnp_bidi_complementary_63_edges_20261214.json').read_text())['result']
 h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593 and len(C)==576
 return C,z['L'],z['R']
if __name__=='__main__':
 if sys.argv[1]=='test':print(json.dumps(test()))
 else:
  C,L,R=actual();mode=sys.argv[1]
  print(json.dumps(solve(C,192,L,R,int(sys.argv[2]),mode!='base',mode.startswith(('pair','multi')),not mode.endswith('-dense'),mode.startswith('multi'),not mode.endswith('-no-parallel'))))
