#!/usr/bin/env python3
"""Independent finite model of the ordered valuation batch and tree frontier.
Not a Vulkan or proof-kernel test.
"""
from collections import defaultdict
from random import Random

def main():
    rng=Random(369)
    trees=joins=rows=0
    for n in list(range(1,257))+[257,511,512,513,1023,1024,1025,2048,8192]:
        nodes=[]; levels=defaultdict(list)
        def build(a,b):
            if b-a==1:
                i=len(nodes); nodes.append((a,b,0,None,None)); return i
            m=a+(b-a)//2; l=build(a,m); r=build(m,b)
            lev=1+max(nodes[l][2],nodes[r][2]); i=len(nodes)
            nodes.append((a,b,lev,l,r)); levels[lev].append(i)
            return i
        root=build(0,n)
        live={i for i,v in enumerate(nodes) if v[2]==0}; released=set()
        for level in sorted(levels):
            for start in range(0,len(levels[level]),4):
                batch=levels[level][start:start+4]; keys=[]; charts=[]; ends=[]
                for i in batch:
                    _,_,_,l,r=nodes[i]
                    assert l in live and r in live and l!=r
                    chart={p:tuple(rng.randrange(0,100) for _ in range(4))
                        for p in rng.sample([2,3,5,7,11,13,17,19,23,29],rng.randrange(0,11))}
                    charts.append(chart)
                    keys.extend((p,chart[p]) for p in sorted(chart)); ends.append(len(keys))
                first=0
                for i,chart,end in zip(batch,charts,ends):
                    got={}
                    for p,(lp,lq,rp,rq) in keys[first:end]:
                        g=min(lp,rq); got[p]=(g,lp+rp-g,lq+rq-g); rows+=1
                    expected={p:(min(v[0],v[3]),v[0]+v[2]-min(v[0],v[3]),v[1]+v[3]-min(v[0],v[3]))
                              for p,v in chart.items()}
                    assert got==expected; first=end
                    _,_,_,l,r=nodes[i]
                    assert l not in released and r not in released
                    live.remove(l);live.remove(r);released.update((l,r));live.add(i);joins+=1
                assert first==len(keys)
        assert live=={root} and len(released)==2*(n-1)
        trees+=1
    print("BATCH_FRONTIER_MODEL_PASS",trees,"trees",joins,"joins",rows,"prime rows",2*joins,"released children")

if __name__=="__main__":
    main()
