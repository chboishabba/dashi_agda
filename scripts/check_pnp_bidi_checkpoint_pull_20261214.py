# Johl Brown / DASHI; ChatGPT-assisted. Source-global demand projection,
# exact named conflict-intersection exclusion, and ordering-only pressure.
import json,sys,time
from pathlib import Path
from collections import Counter

def pull(input_path,frontier_path,output_path):
 v=list(map(int,Path(input_path).read_text().split()));n,m,k,p=v[:4];C=[v[4+3*j:7+3*j] for j in range(m)];B=v[4+3*m:4+3*m+k];X=v[-p:] if p else []
 mask=[sum(1<<r for r in c) for c in C];posts=[sum(1<<j for j,c in enumerate(C) if r in c) for r in range(n)];conf=[posts[a]|posts[b]|posts[c] for a,b,c in C];root=(1<<n)-1
 for j in X:assert root&mask[j]==mask[j];root^=mask[j]
 A=sum(1<<j for j in B if mask[j]&root==mask[j]);Xmask=sum(1<<j for j in X);allcols=(1<<m)-1
 def ids(b):
  while b:
   q=b&-b;yield q.bit_length()-1;b^=q
 def bits(a):return sum(1<<j for j in a)
 f=json.loads(Path(frontier_path).read_text());D={};project=0;paid=0
 for i,z in enumerate(f['frontier']):
  E=bits(z['exterior']);project+=1
  if E&Xmask:paid+=1;continue
  d=E&A
  if d not in D:D[d]=('frontier',i)
 for r,E in enumerate(posts):
  if not(E&Xmask):D.setdefault(E&A,('row',r))
 initial=len(D);blocked=0;proof=[];intersections=0;rounds=0
 while True:
  rounds+=1;kill={};live=A&~blocked
  for d0,ref in D.items():
   d=d0&live
   if not d:break
   h=live
   for j in ids(d):
    intersections+=1;h&=conf[j]&~(1<<j)
    if not h:break
   for j in ids(h):kill.setdefault(j,ref)
  else:
   if not kill:break
   proof.append([dict(j=j,reason=list(ref)) for j,ref in sorted(kill.items())]);blocked|=bits(kill);continue
  break
 dead=[list(ref) for d,ref in D.items() if not(d&(A&~blocked))]
 pressure=[0]*m;hist=Counter()
 for d in D:
  if not d:continue
  w=d.bit_count();hist[w]+=1
  for j in ids(d):pressure[j]+=max(1,1024//w**2)
 z=dict(active=A.bit_count(),projected=project,paid=paid,uniqueProjected=initial,rounds=rounds,intersections=intersections,excluded=list(ids(blocked)),excludedProof=proof,rootRefused=bool(dead),blockedDemands=dead,domainWidths=dict(sorted(hist.items())),pressure=pressure)
 Path(output_path).write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k not in ('excludedProof','pressure','domainWidths')}))
if __name__=='__main__':pull(*sys.argv[1:])
