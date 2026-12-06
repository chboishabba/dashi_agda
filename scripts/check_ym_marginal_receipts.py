#!/usr/bin/env python3
"""Exact receipt audit; no vertex replay or continuum sign certification."""
import argparse,json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

def run(loop,ward):
    r=json.loads(loop.read_text());w=json.loads(ward.read_text());nodes=set(product((0,1),repeat=4))
    assert len(r)==len(w)==len(nodes)==16
    assert {tuple(x['node']) for x in r}=={tuple(x['node']) for x in w}==nodes
    wd={tuple(x['node']):x for x in w};n=0
    for x in r:
        for j in range(3):
            assert F(x['total'][j])==sum(F(x[a][j]) for a in ('tadpole','bubble','haar'));n+=1
        assert F(x['total'][0])==F(wd[tuple(x['node'])]['holonomy']);n+=1
        assert F(x['total'][1])==0;n+=1
        assert F(wd[tuple(x['node'])]['direct'])==-F(10,24)*F(wd[tuple(x['node'])]['curvature_weight']);n+=1
    total=sum(F(x['total'][2]) for x in r)/16;direct=sum(F(x['direct']) for x in w)/16
    assert total==-F(1486855541,10160640000);n+=1
    assert direct==-F(25,128);n+=1
    print(n,'receipt assertions PASS; signed bracket remainder',total-direct,'per CA',(total-direct)/8)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('loop',type=Path);p.add_argument('ward',type=Path);a=p.parse_args();run(a.loop,a.ward)
