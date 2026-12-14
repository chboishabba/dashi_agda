# Johl Brown / DASHI; ChatGPT-assisted. Independent explicit-incidence replay
# and source-global positive lift. No dependence on producer memo or search.
import json,struct,sys,time,hashlib
from pathlib import Path
from collections import Counter

def lift(input_path,proof_path,out_path):
 v=list(map(int,Path(input_path).read_text().split()));n,m,k,p=v[:4];assert (n,m)==(192,576) and len(v)==4+3*m+k+p
 C=[v[4+3*j:7+3*j] for j in range(m)];B=v[4+3*m:4+3*m+k];X=v[-p:] if p else [];assert len(set(B))==k and set(X)<=set(B)
 assert all(len(set(c))==3 and all(0<=r<n for r in c) for c in C)
 mask=[sum(1<<r for r in c) for c in C];post=[[] for _ in range(n)]
 for j,c in enumerate(C):
  for r in c:post[r].append(j)
 allpost=[sum(1<<j for j in a) for a in post];conf=[allpost[a]|allpost[b]|allpost[c] for a,b,c in C];bank=set(B);opts=[[j for j in a if j in bank] for a in post];root=(1<<n)-1
 for j in X:assert root&mask[j]==mask[j];root^=mask[j]
 def ids(b):
  while b:
   q=b&-b;yield q.bit_length()-1;b^=q
 D={};front=set();checks=edges=0; widths=Counter();h=hashlib.sha256();nrec=0;t=time.monotonic()
 with open(proof_path,'rb') as f:
  while data:=f.read(28*16384):
   assert len(data)%28==0;h.update(data)
   for a,b,c,r in struct.iter_unpack('<QQQI',data):
    u=a|(b<<64)|(c<<128);assert u and u&root==u and r<n and u>>r&1 and u not in D
    E=allpost[r]
    for j in opts[r]:
     checks+=1
     if mask[j]&u!=mask[j]:continue
     child=u^mask[j];H=D[child];assert E>>j&1 and not(H>>j&1);E=(E&~(1<<j))|(H&~conf[j]);front.discard(child);edges+=1
    D[u]=E;front.add(u);widths[E.bit_count()]+=1;nrec+=1
 Xmask=sum(1<<j for j in X); A=sum(1<<j for j in B if mask[j]&root==mask[j]);V=Xmask|A
 rows=[]
 for u in sorted(front):
  E=D[u];d=E&A;paid=bool(E&Xmask)
  rows.append(dict(residual=hex(u),uncovered=u.bit_count(),exterior=list(ids(E)),live=list(ids(d)),paid=paid))
 z=dict(records=nrec,incidenceChecks=checks,discharges=edges,frontierRoots=len(front),rootRefused=root in D,globalDistinctFrontier=len({D[u] for u in front}),rootBlocked=sum(not(D[u]&V) for u in front),widthHistogram=dict(sorted(widths.items())),checkpointSha256=h.hexdigest(),frontier=rows,wallSeconds=time.monotonic()-t)
 Path(out_path).write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k not in ('frontier','widthHistogram')}),flush=True)
if __name__=='__main__':lift(*sys.argv[1:])
