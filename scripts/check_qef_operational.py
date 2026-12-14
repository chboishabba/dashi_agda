#!/usr/bin/env python3
"""Finite QEF operational weld: actual donor orbit and signed FRACTRAN gates.
Johl Brown/DASHI: original orbit, FRACDASH and trialectic carry. DuPont:
five stages; JD Redding: converse traversal (Plate XIX). Selected example,
not the external challenge or proof-kernel verification.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
from collections import Counter
import argparse, json, re

STAGES = ('invitation','psalmody','reading','canticle','dismissal')
ROLES = ('sign','object','interpretant')
SITES = ('TL','TM','TR','ML','MM','MR','BL','BM','BR')
TIMES = tuple('t'+str(i) for i in range(12))
SSP = (2,3,5,7,11,13,17,19,23,29,31,41,47,59,71)
# Both realizations are selected finite charts of the original prime lanes.
# The one-hot variant follows FRACDASH's three state-prime register pattern.
OFFSET = ((2,),(3,), (5,7,11,13,17),19,23,29)
ONEHOT = ((2,3,5),(7,11,13),(17,19,23,29,31),41,47,59)

def load(root):
    orbit=(root/'DASHI/Foundations/C3NineSiteAlternatingOrbitExact.agda').read_text()
    chart=(root/'DASHI/Foundations/C3NineSiteBalancedChartExact.agda').read_text()
    weld=(root/'DASHI/Reasoning/QEFGCPEDConnectedTransportExact.agda').read_text()
    prim=(root/'DASHI/Biology/SignedSSPFRACTRANWeaveExact.agda').read_text()
    return dict(orbit=re.findall(r'^orbit (t\d+) = (\w+)$',orbit,re.M),
                shift=re.findall(r'^shift4 (t\d+) = (t\d+)$',orbit,re.M),
                chart=re.findall(r'^encode (\w+) = point (\w+) (\w+)$',chart,re.M),
                roles=re.findall(r'^stageRole R\.(\w+) = R\.(\w+)$',weld,re.M),
                primes=[int(x) for x in re.findall(r'^primeValue ssp\d+ = (\d+)$',prim,re.M)])

def scan(program,n):
    for k,f in enumerate(program):
        if n % f.denominator == 0:
            return k, n//f.denominator*f.numerator
    return None

def sitecode(site,lanes):
    a,b=site
    x,y,*_=lanes
    return x[0]**(a+1)*y[0]**(b+1) if len(x)==1 else x[a+1]*y[b+1]

def statecode(site,stage,depth,face,link,lanes):
    _,_,tags,h,q,l=lanes
    return sitecode(site,lanes)*tags[stage]*h**depth*q**face*l**link

def fractions(positions,lanes):
    _,_,tags,h,q,l=lanes
    return tuple(Fraction(tags[(i+1)%5]*sitecode(positions[(i+1)%5],lanes),
                          tags[i]*sitecode(positions[i],lanes)) *
                 (Fraction(h,q) if i==3 else Fraction(1,l) if i==4 else 1)
                 for i in range(5))

def strict_program(positions):
    """Two-microstep one-hot gate; 71^k is the intermediate tag.
    Higher marker powers must occur before lower ones in the scan.
    No coordinate factor can cancel against the marker.
    """
    _,_,tags,h,q,l=ONEHOT
    begin=tuple(Fraction(71**(i+1),tags[i]*sitecode(positions[i],ONEHOT)*
                         (q if i==3 else l if i==4 else 1)) for i in range(5))
    finish=tuple(Fraction(tags[(i+1)%5]*sitecode(positions[(i+1)%5],ONEHOT)*
                          (h if i==3 else 1),71**(i+1)) for i in range(5))
    return begin+finish[::-1],tuple(1/f for f in finish)+tuple(1/f for f in begin[::-1])

def tri(v):return (v+1)%3-1

def face_output(sites,tag):
    return tuple(tri(sum(s[k] for s in sites)) for k in range(2))+(tag,)

def check(data):
    orbit,shift,roles=(dict(data[k]) for k in ('orbit','shift','roles'))
    tr={'neg':-1,'zero':0,'pos':1}
    chart={s:(tr[a],tr[b]) for s,a,b in data['chart']}
    assert tuple(data['primes'])==SSP
    assert tuple(roles[s] for s in STAGES)==('sign','sign','object','interpretant','sign')
    assert len(set(chart.values()))==9
    counts=Counter(); sample=None
    def ok(name,p):
        if not p: raise AssertionError(name)
        counts[name]+=1
    for t in TIMES:
        src=tuple(chart[orbit[u]] for u in (t,shift[t],shift[shift[t]]))
        positions=tuple(src[ROLES.index(roles[s])] for s in STAGES)
        deltas=tuple(tuple(positions[(i+1)%5][k]-positions[i][k] for k in range(2)) for i in range(5))
        ok('signed cycle',tuple(sum(d[k] for d in deltas) for k in range(2))==(0,0) and deltas[0]==deltas[4]==(0,0))
        ok('three nonzero directed edges',all(d!=(0,0) for d in deltas[1:4]))
        for a,b in product(src,repeat=2):
            for k in range(2):
                d=b[k]-a[k]; num=max(d,0); den=max(-d,0)
                ok('signed exponent balance and reverse',a[k]+1>=den and (b[k]+1)+den==(a[k]+1)+num and a[k]-b[k]==-d)
        # Selected cyclic synthesis: AB=(A,B,C), BC=(B,C,A), CA=(C,A,B).
        cells=tuple(s+(0,) for s in src); a,b,c=cells
        edge=((a,b,c),(b,c,a),(c,a,b))
        ok('actual cyclic cell synthesis',all(edge[i][1]==edge[(i+1)%3][0] and edge[i][1:]+edge[i][:1]==edge[(i+1)%3] for i in range(3)))
        ok('edge readback',(edge[0][0],edge[0][1],edge[1][1])==cells)
        out=[face_output(src,f) for f in (-1,0,1)]
        ok('face-dependent carry',len(set(out))==3 and {x[:2] for x in out}=={out[0][:2]})
        for lanes in (OFFSET,ONEHOT):
            prog=fractions(positions,lanes); inv=tuple(1/f for f in prog)
            ok('prime lane separation',len(set(sum((list(x) if isinstance(x,tuple) else [x] for x in lanes),[])))==sum(len(x) if isinstance(x,tuple) else 1 for x in lanes))
            for depth,face,link in product(range(4),range(2),range(2)):
                n=statecode(positions[0],0,depth,face,link,lanes); initial=n
                h,q,l=depth,face,link
                for i in range(5):
                    a=scan(prog,n)
                    if (i==3 and not q) or (i==4 and not l):
                        ok('missing token blocks',a is None);break
                    if i==3:h+=1;q-=1
                    if i==4:l-=1
                    target=statecode(positions[(i+1)%5],(i+1)%5,h,q,l,lanes)
                    ok('integer first applicable',a==(i,target))
                    ok('unique enabled rule',sum(n%f.denominator==0 for f in prog)==1)
                    ok('reciprocal reverse on image',scan(inv,target)==(i,n))
                    n=target
                else:
                    ok('coordinate returns but history grows',n==statecode(positions[0],0,depth+1,0,0,lanes) and n!=initial)
                    for i in reversed(range(5)): j,n=scan(inv,n);ok('whole trace inverse',j==i)
                    ok('initial restored',n==initial)
            if t=='t0' and lanes==ONEHOT:
                sample=dict(sites=src,positions=positions,deltas=deltas,forward=[str(f) for f in prog],inverse=[str(f) for f in inv],face_outputs=out)
        strict,reverse=strict_program(positions)
        for i,site,depth,face,link in product(range(5),chart.values(),range(4),range(2),range(2)):
            n=statecode(site,i,depth,face,link,ONEHOT)
            enabled=site==positions[i] and not (i==3 and not face) and not (i==4 and not link)
            a=scan(strict,n)
            if not enabled:
                ok('strict source/guard refusal',a is None)
                continue
            ok('strict exact entry',a is not None and a[0]==i)
            mid=a[1]; target=statecode(positions[(i+1)%5],(i+1)%5,depth+(i==3),face-(i==3),link-(i==4),ONEHOT)
            ok('strict priority exit',scan(strict,mid)==(9-i,target))
            ok('strict reverse entry',scan(reverse,target)==(i,mid))
            ok('strict reverse exit',scan(reverse,mid)==(9-i,n))
        for i in range(5):
            # Lower marker powers divide the intermediate; reversed priority
            # would incorrectly choose an earlier exit for k>1.
            mid=71**(i+1)
            ok('marker order exact',scan(strict,mid)[0]==9-i)
            if i:
                ok('ascending marker order fails',scan(strict[:5]+strict[5:][::-1],mid)[0]==5)
    # Domain admission matters: a reduced fraction may cancel unchanged
    # coordinate primes. The interpreter alone cannot certify the source chart.
    positions=sample['positions']; prog=fractions(positions,ONEHOT)
    wrong=next(p for p in chart.values() if p!=positions[0])
    ok('wrong chart needs separate admission',scan(prog,statecode(wrong,0,0,1,1,ONEHOT)) is not None)
    return dict(checks=dict(counts),total=sum(counts.values()),sample=sample)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--snapshot',type=Path);args=ap.parse_args()
    data=json.loads(args.snapshot.read_text()) if args.snapshot else load(Path(__file__).resolve().parents[1])
    print(json.dumps(check(data),indent=2))
