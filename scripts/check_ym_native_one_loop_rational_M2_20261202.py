#!/usr/bin/env python3
"""Strict rational SU2 native one-loop transverse Hessian at coarse side 2.
Uses exact integer Laurent native H/B and exact quaternion derivative tensors.
No floating arithmetic in the verdict. A finite high-momentum sign is NOT
the infinite-volume marginal beta coefficient.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import sympy as sp
from check_ym_native_bloch_quantum_certificate_20261202 import (
    OFFSETS,FACES,FREE,SELECTED,FIDS,SIDS,step,label,RF,RS,
    HCOEF,BCOEF,CCOEF)
from check_ym_native_quaternion_jet_exact_20261202 import TENSORS

def at(symbol,wave,n,m):
    out=sp.zeros(n,m)
    for (i,j,shift),v in symbol.items():
        sg=-1 if sum(wave[k]*shift[k] for k in range(4))%2 else 1
        out[i,j]+=sg*sp.Rational(v)
    return out

def sources():
    # Actual positive oriented four-edge plaquette paths, per native
    # 16-site coarse-root cell. Keep root translations on each edge.
    faces=[]
    for offset in OFFSETS:
        for i,j in FACES:
            edges=[]
            for x,d in ((offset,i),(step(offset,i),j),
                        (step(offset,j),i),(offset,j)):
                root,parity,axis=label(x,d)
                edges.append((FIDS.get((parity,axis),-1),
                              SIDS.get((parity,axis),-1),root))
            faces.append(edges)
    return faces

def main():
    waves=list(product((0,1),repeat=4))
    p=(1,0,0,0)
    H={w:at(HCOEF,w,45,45) for w in waves}
    G={w:h.inv() for w,h in H.items()}
    direction=[i for i,(_,axis) in enumerate(SELECTED) if axis==1][0]
    u=sp.eye(4)[:,direction]
    z=-G[p]*at(BCOEF,p,45,4)*u
    assert H[p]*z+at(BCOEF,p,45,4)*u==sp.zeros(45,1)
    K=[defaultdict(Q) for _ in range(3)]
    J=[defaultdict(Q) for _ in range(2)]
    for edges in sources():
        v=[]
        for a,i,shift in edges:
            x=z[a] if a>=0 else u[i] if i>=0 else 0
            v.append(Q(x)*(-1 if shift[0]%2 else 1))
        for l,(a,_,ra) in enumerate(edges):
            if a<0:continue
            for m,(d,_,rb) in enumerate(edges):
                if d<0:continue
                delta=tuple(y-x for x,y in zip(ra,rb))
                for c in range(3):
                    value=Q(0)
                    for powers,kval in TENSORS[l,c,m,c].items():
                        if sum(powers)!=2:continue
                        indices=[k for k,n in enumerate(powers) for _ in range(n)]
                        value+=kval*v[indices[0]]*v[indices[1]]
                    K[c][a,d,delta]+=value
                for t,(c,e) in enumerate(((0,1),(1,0))):
                    value=Q(0)
                    for powers,kval in TENSORS[l,c,m,e].items():
                        if sum(powers)==1:
                            value+=kval*v[powers.index(1)]
                    J[t][a,d,delta]+=value*(-1 if ra[0]%2 else 1)
    K=[{k:v for k,v in item.items() if v} for item in K]
    J=[{k:v for k,v in item.items() if v} for item in J]
    direct=loop=Q(0)
    for wave in waves:
        g=G[wave]
        other=G[tuple((wave[i]+p[i])%2 for i in range(4))]
        for symbol in K:
            direct+=Q(sp.trace(g*at(symbol,wave,45,45)))
        for symbol in J:
            j=at(symbol,wave,45,45)
            loop+=Q(sp.trace(other*j*g*j.T))
    direct/=16
    loop/=32
    haar=-sum(Q(entry)**2 for entry in z)
    total=direct-loop+haar
    assert direct==Q(30473389,1756160),direct
    assert loop==Q(427459553,27659520),loop
    assert haar==Q(-365,98),haar
    assert total==Q(-40417021,22127616),total
    assert total<0
    print("PASS exact rational native transverse first quantum Hessian:")
    print("direct",direct,"loop",loop,"Haar",haar,
          "total per coarse cell",total,"total all cells",16*total)
if __name__=="__main__":main()
