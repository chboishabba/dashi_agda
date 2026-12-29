"""Direct terminal packet callback through original persistent acquisition.
Synthetic centered families, original persistent code; no FM claim.
"""
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
from random import Random
from check_monic_fm_packet_persistent import PacketCoordinates
from check_monic_fm_packet_residual import Cancel
from check_monic_fm_direct_packet import PacketSink
from check_monic_fm_persistent import acquire, axpy, dot, tidy


def check():
    rng=Random(369);checks=members=nonmembers=0
    for m,g,sign in product((5,25,125),(5,25),(1,-1)):
        P=PacketCoordinates(m,{'x':(Cancel(sign),g)})
        family=tuple(((1,0,((),(q*(g//5),0),(0,0))),q) for q in range(-2,3))
        rowspec=[(1,0),(1,1),(5,3),(5,4),(1,0)]
        def row(r):
            c,p=rowspec[r];out={}
            for k,q in family:
                z,s=P.representative(('x',k))
                if z is not None:out[z]=out.get(z,0)+s*c*q**p
            return tidy(out,m)
        keys=set().union(*(row(r) for r in range(len(rowspec))))
        def column(*k):return {r:v for r in range(len(rowspec)) if (v:=row(r).get(k,0))}
        calls=[0]
        def direct(r,coords):
            calls[0]+=1;c,p=rowspec[r];sink=PacketSink(coords,'x',m,1,lambda k:True)
            sink.family(c,p,tuple((k,q) for k,q in family if pow(q,p,m)))
            coords.direct_families=getattr(coords,'direct_families',0)+sink.direct
            return sink.out
        with TemporaryDirectory() as d:
            for t in range(12):
                x={k:rng.randrange(m) for k in sorted(keys,key=repr)}
                rhs={r:dot(row(r),x,m) for r in range(len(rowspec))}
                # Force a nonzero repeated-row contradiction on odd cases.
                if t%2:rhs[4]=(rhs[0]+1)%m
                b=tidy(rhs,m);path=Path(d)/str(t)
                for r in range(len(rowspec)):
                    assert direct(r,P)==P.row(row(r));checks+=1
                first=acquire(column,row,b,m,m,coordinate_map=P,direct_packet_row=direct,max_rounds=1,checkpoint=path,identity='fixture')
                assert first['status'] in ('MEMBER','NONMEMBER','UNKNOWN_RESOURCE');checks+=1
                try:acquire(column,row,b,m,m,coordinate_map=P,checkpoint=path,identity='fixture')
                except AssertionError:checks+=1
                else:raise AssertionError('expanded mode accepted direct checkpoint')
                out=acquire(column,row,b,m,m,coordinate_map=P,direct_packet_row=direct,max_rounds=12,checkpoint=path,identity='fixture')
                assert out['status']==('NONMEMBER' if t%2 else 'MEMBER');checks+=1
                if t%2:
                    cert=out['certificate'];assert all(not dot(column(*k),cert,m) for k in keys) and dot(b,cert,m);nonmembers+=1
                else:
                    assert all(dot(row(r),out['witness'],m)==rhs[r] for r in range(len(rowspec)));members+=1
                checks+=1
        assert calls[0]>0;checks+=1
    print('PASS',checks,'direct callback/checkpoint tests;',members,'positive;',nonmembers,'negative')

if __name__=='__main__':check()
