# Source-global clauses can be used on a reached residual U if they touch U
# in every column (cannot have been paid by any disjoint prefix).
import json,random,time,hashlib
from pathlib import Path
P=Path(__file__).parent;C=json.loads((P/'columns.json').read_text());inc=json.loads((P/'incumbent.json').read_text());F=json.loads((P/'frontier2.json').read_text());n=192;m=576;R=(1<<n)-1;allcols=(1<<m)-1
mask=[sum(1<<r for r in c) for c in C];post=[sum(1<<j for j,c in enumerate(C) if r in c) for r in range(n)];D={}
for i,z in enumerate(F['frontier']):
 e=sum(1<<j for j in z['exterior']);D.setdefault(e,i)
ordered=sorted(D,key=lambda e:(e.bit_count(),e));rng=random.Random(369175);seen=set();checks=0;rowDead=0;new=[];dead=0;t=time.monotonic()
for trial in range(64):
 order=inc.copy();rng.shuffle(order);u=R;chosen=[]
 for j in order:
  assert u&mask[j]==mask[j];u^=mask[j];chosen.append(j)
  if len(chosen)<24 or u in seen:continue
  seen.add(u);A=sum(1<<k for k,v in enumerate(mask) if v&u==v);touch=sum(1<<k for k,v in enumerate(mask) if v&u);rows=[r for r in range(n) if u>>r&1];rd=any(not(post[r]&A) for r in rows)
  if rd:rowDead+=1;continue
  for e in ordered:
   checks+=1
   if not e&A and not e&~touch:
    dead+=1;new.append(dict(pins=chosen.copy(),residual=hex(u),frontierIndex=D[e],width=e.bit_count()));break
z=dict(scope='Full original bank; independently verified incumbent prefixes; source-global touch-safe residual refusal; no full witness',states=len(seen),rowDead=rowDead,nonRowRefusals=dead,clauseChecks=checks,witnessed=new,wallSeconds=time.monotonic()-t);(P/'local_projection.json').write_text(json.dumps(z));print(json.dumps({k:v for k,v in z.items() if k!='witnessed'}))
