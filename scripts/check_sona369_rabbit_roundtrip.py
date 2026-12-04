"""Schematic polygonal reconstruction, not source-image digitization.
Gerdes, Geometria Sona de Angola, vol 1, ch 3, figs 30–34, pp 48–51.
https://pdfcoffee.com/geometria-sona-volume-1-pdf-free.html
Phillips, My Emergent African Great Story, printed p30 fig3:
https://www.actionresearch.net/writings/phillipsphd/W1.pdf#page=15
Original tradition: Cokwe/Ngangela practitioners; historical record Dos Santos
1961 p87, Fontinha 1983 pp183–184, Pearson 1977 p144 (via Gerdes).
DASHI: chosen schematic coordinates and executable predicate comparison.
"""
from shapely.geometry import LineString, Point
from shapely.ops import unary_union, polygonize
from collections import Counter, defaultdict
from itertools import product
from math import atan2
from PIL import Image, ImageDraw
from scipy.ndimage import label
import numpy as np

Q = [
 [(10,0),(3,-6),(-4,-7),(-8,-3),(-8,3),(-4,7),(3,6),(10,0)],
 [(10,0),(16,-6),(22,-8),(28,-4),(28,3),(20,10)],
 [(10,0),(20,10)],
 [(20,10),(10,20)],
 [(-12,20),(-6,14),(0,13),(5,16),(10,20)],
 [(-12,20),(-6,26),(0,27),(5,24),(10,20)],
 [(10,20),(20,30)],
 [(20,10),(30,20)],
 [(20,30),(30,20)],
 [(-12,20),(-18,10),(-20,0),(-19,-10),(-13,-18),(0,-21),(15,-20),(28,-17),(40,-12)],
]
def rot(p,k):
 x,y=p
 for _ in range(k):x,y=60-y,x
 return x,y
base=[list(map(lambda p:rot(p,k),q)) for k in range(4) for q in Q]

def edit(lines, center, kind):
 x,y=center; out=[]; ends=[]
 for q in lines:
  q=list(q)
  for idx,adj in [(0,1),(-1,-2)]:
   if q[idx]==center:
    dx=q[adj][0]-x;dy=q[adj][1]-y
    q[idx]=(x+(3 if dx>0 else -3),y+(3 if dy>0 else -3));ends.append(q[idx])
  out.append(q)
 assert len(ends)==4 and len(set(ends))==4
 axis=0 if kind=='vertical' else 1
 for v in (-3,3):out.append([p for p in ends if p[axis]==center[axis]+v])
 return out

labels={'A':(30,30),'B':(50,50),'C':(10,10),'D':(50,10),'E':(10,50)}
def faces(lines):
 return list(polygonize(unary_union([LineString(q) for q in lines])))
def signature(lines):
 fs=faces(lines)
 return tuple(next((i for i,f in enumerate(fs) if f.contains(Point(p))),-1) for p in labels.values())
def access(lines):
 a,*rest=signature(lines);return tuple(int(a==x) for x in rest)

def strand_count(lines):
 inc=defaultdict(list)
 for i,q in enumerate(lines):
  for end in (0,1):
   p=q[0] if end==0 else q[-1];a=q[1] if end==0 else q[-2]
   inc[p].append((atan2(a[1]-p[1],a[0]-p[0]),2*i+end))
 mate={}
 for p,ds in inc.items():
  assert len(ds) in (2,4),(p,ds)
  ds=sorted(ds);n=len(ds)
  for j,(_,d) in enumerate(ds):mate[d]=ds[(j+n//2)%n][1]
 unseen=set(mate); cycles=0
 while unseen:
  d=next(iter(unseen));stack=[d];cycles+=1
  while stack:
   d=stack.pop()
   if d not in unseen:continue
   unseen.remove(d);stack.extend((d^1,mate[d]))
 return cycles

def raster(lines,scale):
 im=Image.new('1',(104*scale+1,104*scale+1),1)
 draw=ImageDraw.Draw(im)
 for q in lines:draw.line([((x+22)*scale,(y+22)*scale) for x,y in q],fill=0,width=1)
 lab,_=label(np.array(im))
 ids=[lab[(y+22)*scale,(x+22)*scale] for x,y in labels.values()]
 assert all(ids)
 return tuple(int(ids[0]==v) for v in ids[1:])

def campaign():
 sites=((30,40),(20,30),(30,20),(40,30))
 kinds=('cross','vertical','horizontal')
 hist=Counter(); winners=[]; trials=0
 assert (len(faces(base)),strand_count(base),access(base))==(21,1,(0,0,0,0))
 modified=edit(base,sites[0],'vertical')
 assert (len(faces(modified)),strand_count(modified),access(modified))==(20,1,(1,0,0,0))
 print('precursor:',len(faces(base)),strand_count(base),access(base))
 print('rabbit:',len(faces(modified)),strand_count(modified),access(modified))
 for ts in product(kinds,repeat=4):
  lines=base
  for p,k in zip(sites,ts):
   if k!='cross':lines=edit(lines,p,k)
  a=access(lines);c=strand_count(lines);hist[c]+=1
  good=('vertical','horizontal','vertical','horizontal')
  bad=('horizontal','vertical','horizontal','vertical')
  assert a==tuple(int(ts[i]==good[i]) for i in (0,2,3,1))
  assert c==1+sum(x==y for x,y in zip(ts,bad))
  for scale in (3,6):
   assert raster(lines,scale)==a,(ts,a,scale,raster(lines,scale))
   trials+=1
  if a==(1,0,0,0) and c==1:winners.append(ts)
 assert trials==162 and winners==[('vertical','cross','cross','cross')]
 assert hist=={1:16,2:32,3:24,4:8,5:1}
 print('81 configurations; raster cross-checks',trials,'PASS')
 print('factorized access and strand count: 81/81 PASS')
 print('strand count histogram',sorted(hist.items()))
 print('rabbit access + one strand winners',len(winners),winners)
 print('minimum edits',min(sum(t!='cross' for t in w) for w in winners))
 # Given one geometrically privileged location, 3! assignments of other actors
 # remain compatible with the access vector; geometry does not identify them.
 from itertools import permutations
 assignments=list(permutations(('lion','leopard','hyena')))
 assert len(assignments)==6
 print('unresolved role assignments with rabbit fixed:',len(assignments))

if __name__=='__main__':campaign()
