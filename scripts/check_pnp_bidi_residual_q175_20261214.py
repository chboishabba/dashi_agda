# Johl Brown / DASHI; ChatGPT-assisted. Reconstruct source, run C++ producer, independently replay and lift.
import json,struct,sys,hashlib,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
def run(p):
 C=json.loads((p/'columns.json').read_text()); s=json.loads((p/'state.json').read_text()); n=192;m=len(C)
 assert m==576 and len(set(s['bank']))==len(s['bank']) and set(s['pins'])<=set(s['bank'])
 assert all(len(set(c))==3 and all(0<=r<n for r in c) for c in C)
 h=2166136261
 for c in C:
  for r in c:h=((h^r)*16777619)&0xffffffff
 assert h==2953556593
 mask=[sum(1<<r for r in c) for c in C]; post=[[j for j in s['bank'] if r in C[j]] for r in range(n)]
 allpost=[sum(1<<j for j,c in enumerate(C) if r in c) for r in range(n)]
 conf=[allpost[c[0]]|allpost[c[1]]|allpost[c[2]] for c in C];B=sum(1<<j for j in s['bank']);X=sum(1<<j for j in s['pins'])
 def ids(b):
  while b:
   q=b&-b;yield q.bit_length()-1;b^=q
 results=[]
 for b,name in [(89,'proof89.bin'),(353,'proof353.bin'),(-1,'proofRoot.bin')]:
  pins=s['pins']+([b] if b>=0 else []);assert set(pins)<=set(s['bank']);root=(1<<n)-1
  for j in pins:assert root&mask[j]==mask[j];root^=mask[j]
  data=(p/name).read_bytes();assert len(data)%28==0;seen=set();checks=edges=0
  for a,c,d,r in struct.iter_unpack('<QQQI',data):
   u=a|(c<<64)|(d<<128)
   assert u and u&root==u and r<n and u>>r&1 and u not in seen
   for j in post[r]:
    checks+=1;v=mask[j]
    if v&u==v:edges+=1;assert u^v in seen,(b,r,j)
   seen.add(u)
  assert root in seen
  results.append(dict(branch=b,nodes=len(seen),incidence_checks=checks,child_edges=edges,bytes=len(data),sha256=hashlib.sha256(data).hexdigest()))
 D={};edges=checks=0
 for a,b,c,r in struct.iter_unpack('<QQQI',(p/'proofRoot.bin').read_bytes()):
  u=a|(b<<64)|(c<<128);E=allpost[r]
  for j in ids(allpost[r]&B):
   if mask[j]&u!=mask[j]:continue
   H=D[u^mask[j]];assert E>>j&1 and not(H>>j&1)
   E=(E&~(1<<j))|(H&~conf[j]);edges+=1
  for j in ids(E):
   checks+=1;assert mask[j]&u and (not(B>>j&1) or mask[j]&u!=mask[j])
  D[u]=E
 E=D[root];assert not E&X
 return dict(fingerprint=h,results=results,lift=dict(nodes=len(D),discharges=edges,boundaryChecks=checks,exterior=list(ids(E)),rootWidth=E.bit_count()),status="PASS")
def regenerate(p):
 js="""const G=require('./check_pnp_bidi_partition_synthesis_20261214.js');let C;G.wideCampaign({},0,(n,c,_,o)=>{if(n===192&&c.length===576&&o.seed===370)C=c;return {}});const s=require('./receipts/pnp_bidi_boundary_fan_actual_20261214.json').states.find(s=>s.index===175);if(!C||!s)throw Error('source');console.log(JSON.stringify({C,s}));"""
 a=json.loads(subprocess.check_output(['node','-e',js],cwd=here));C=a['C'];s=a['s']
 (p/'columns.json').write_text(json.dumps(C));(p/'state.json').write_text(json.dumps(s))
 inp=' '.join(map(str,[192,len(C),len(s['bank']),len(s['pins'])]+[r for c in C for r in c]+s['bank']+s['pins']))
 subprocess.run(['g++','-O3','-std=c++17',str(here/'pnp_bidi_residual_q175_20261214.cpp'),'-o',str(p/'residual')],check=True)
 for b,name in [(89,'proof89.bin'),(353,'proof353.bin'),(-1,'proofRoot.bin')]:
  subprocess.run([str(p/'residual'),str(b),'3000000',str(p/name)],input=inp,text=True,check=True)
if __name__=='__main__':
 if len(sys.argv)>1: print(json.dumps(run(Path(sys.argv[1]))))
 else:
  with tempfile.TemporaryDirectory() as t:
   p=Path(t);regenerate(p);print(json.dumps(run(p)))
