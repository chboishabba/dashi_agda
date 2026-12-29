#!/usr/bin/env python3
"""Audit original QEF donor geometry, not the synthetic five-gate scheduler."""
import argparse, json, re
from pathlib import Path
from itertools import product, permutations
from collections import Counter, deque
from fractions import Fraction

STAGES = ('invitation','psalmody','reading','canticle','dismissal')
CLASSES = ('A','D+','C','D-','B')
TRIT = {'neg':-1,'zero':0,'pos':1}

def load(root):
    o=(root/'DASHI/Foundations/C3NineSiteAlternatingOrbitExact.agda').read_text()
    c=(root/'DASHI/Foundations/C3NineSiteBalancedChartExact.agda').read_text()
    a=(root/'DASHI/Reasoning/QEFGCPEDAntipodalFiveWeldExact.agda').read_text()
    s=(root/'DASHI/Biology/SignedSSPFRACTRANWeaveExact.agda').read_text()
    return dict(primes=[int(x) for x in re.findall(r'^primeValue ssp\d+ = (\d+)$',s,re.M)],orbit=re.findall(r'^orbit (t\d+) = (\w+)$',o,re.M),
                shift=re.findall(r'^shift4 (t\d+) = (t\d+)$',o,re.M),
                chart=re.findall(r'^encode (\w+) = point (\w+) (\w+)$',c,re.M),
                stageClass=re.findall(r'^stageClass Relay\.(\w+) = O\.(\w+)$',a,re.M))

def cls(p):
    x,y=p
    return 'C' if not x and not y else 'A' if not y else 'B' if not x else 'D+' if x==y else 'D-'

def d2(a,b): return sum((x-y)**2 for x,y in zip(a,b))
def det(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def flat(x): return tuple(z for p in x for z in p)
def rot(x): return x[1:]+x[:1]
def diff(a,b): return tuple(y-x for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))

def native_program(config, primes):
    # 12 coordinate lanes (six complementary pairs), two phase lanes,
    # one internal macro marker. No new spatial sites are introduced.
    assert len(primes)==len(set(primes))==15
    def encode(t,x):
        n=primes[12]**t*primes[13]**(11-t)
        for j,v in enumerate(flat(x)):
            n*=primes[2*j]**(v+1)*primes[2*j+1]**(1-v)
        return n
    marker=lambda t: primes[14]**(t+1)
    entry=tuple(Fraction(marker(t),encode(t,config(t))) for t in range(12))
    exit=tuple(Fraction(encode((t+1)%12,config((t+1)%12)),marker(t)) for t in range(12))
    return encode,marker,entry+exit[::-1],tuple(1/f for f in exit)+tuple(1/f for f in entry[::-1])

def scan(program,n):
    for k,f in enumerate(program):
        if n%f.denominator==0:return k,n//f.denominator*f.numerator
    return None

def check(data):
    chart={s:(TRIT[a],TRIT[b]) for s,a,b in data['chart']}
    orbit,shift=map(dict,(data['orbit'],data['shift']))
    if 'stageClass' in data:
        m={'firstAxis9':'A','secondAxis9':'B','centre9':'C','sameSignDiagonal9':'D+','oppositeSignDiagonal9':'D-'}
        assert tuple(m[dict(data['stageClass'])[s]] for s in STAGES)==CLASSES
    pts=tuple(chart.values()); seq=tuple(chart[orbit[f't{i}']] for i in range(12))
    config=lambda t: tuple(seq[(t+4*j)%12] for j in range(3))
    counts=Counter()
    def ok(label,cond):
        assert cond,label
        counts[label]+=1
    edges={frozenset((cls(a),cls(b))) for a,b in product(pts,repeat=2) if d2(a,b)==1}
    expected={frozenset((a,b)) for a,b in product(('A','B'),('C','D+','D-'))}
    ok('quotient exactly K2,3',edges==expected)
    for a,b in product(pts,repeat=2):
        if d2(a,b)==1: ok('native unit edge flips parity',((sum(a)-sum(b))%2)==1)
    adjacent=lambda a,b:frozenset((a,b)) in edges
    for p in product(CLASSES,repeat=5):
        ok('no five-edge closed quotient walk',not all(adjacent(p[i],p[(i+1)%5]) for i in range(5)))
    # All shortest lifts of the SELECTED old stage-class order.
    options=[]
    for a,b in zip(CLASSES,CLASSES[1:]+CLASSES[:1]):
        options.append([(a,b)] if adjacent(a,b) else [(a,c,b) for c in CLASSES if adjacent(a,c) and adjacent(c,b)])
    lifts=[]
    for pieces in product(*options):
        route=tuple(x for p in pieces for x in p[:-1])+(pieces[-1][-1],)
        ok('shortest selected order lift',len(route)==9 and all(adjacent(a,b) for a,b in zip(route,route[1:])))
        lifts.append(route)
    ok('all twelve shortest lifts distinct',len(set(lifts))==12)
    # General finite triple metric proof over all 9^3 actual site triples.
    for x in product(pts,repeat=3):
        u,v,w=map(flat,(x,rot(x),rot(rot(x))))
        D=d2(u,v); e,f=diff(u,v),diff(u,w)
        ok('cyclic configuration equal sides',D==d2(v,w)==d2(w,u))
        ok('scaled Gram determinant',4*(dot(e,e)*dot(f,f)-dot(e,f)**2)==3*D*D)
        ok('triangle collapses only for constant triple',(D==0)==(x[0]==x[1]==x[2]))
    phase=[]
    for t in range(12):
        x=config(t); area=abs(det(*x)); D=d2(flat(x),flat(rot(x)))
        ok('actual shift rotates full state',shift[f't{t}']==f't{(t+4)%12}' and config((t+4)%12)==rot(x))
        ok('converse is actual inverse',config((t+8)%12)==rot(rot(x)) and config((t+8+4)%12)==x)
        for j in range(3):
            route=[seq[(t+4*j+k)%12] for k in range(5)]
            reverse=[seq[(t+4*j+4-k)%12] for k in range(5)]
            ds=[diff(a,b) for a,b in zip(route,route[1:])]
            ok('actual four-step unit path',all(d2(a,b)==1 for a,b in zip(route,route[1:])))
            ok('signed path telescopes',tuple(map(sum,zip(*ds)))==diff(route[0],route[-1]))
            ok('reverse same path',reverse==route[::-1])
            # Real numeric fractions use per-coordinate valuation offset +1;
            # their guards do not by themselves certify source admission.
            code=lambda p: 2**(p[0]+1)*3**(p[1]+1)
            n=code(route[0]); fs=[Fraction(code(b),code(a)) for a,b in zip(route,route[1:])]
            for q,b in zip(fs,route[1:]):
                ok('unit signed fraction applies',n%q.denominator==0); n=n//q.denominator*q.numerator
                ok('unit signed fraction destination',n==code(b))
            for q,a in zip(reversed(fs),reversed(route[:-1])):
                q=1/q; ok('inverse unit fraction applies',n%q.denominator==0); n=n//q.denominator*q.numerator
                ok('inverse unit fraction destination',n==code(a))
        ok('area class',area==(0 if t%2==0 else 2))
        ok('nondegenerate full-state orbit',D==(12 if t%2==0 else 8))
        phase.append(dict(t=t,sites=x,area2=area,edge2=D))
    for p in product(range(3),repeat=5):
        ok('no C5 to C3 generator intertwiner',not all(p[(i+1)%5]==(p[i]+1)%3 for i in range(5)))
    encode,marker,program,inverse=native_program(config,data['primes'])
    for t in range(12):
        prev=(t-1)%12
        for x in product(pts,repeat=3):
            n=encode(t,x)
            if x!=config(t):
                ok('full source forward refusal',scan(program,n) is None)
                ok('full source reverse refusal',scan(inverse,n) is None)
                continue
            m=marker(t); target=encode((t+1)%12,config((t+1)%12))
            ok('native entry consumes entire source',scan(program,n)==(t,m))
            ok('native exit exact next configuration',scan(program,m)==(23-t,target))
            ok('native reverse entry',scan(inverse,n)==(prev,marker(prev)))
            ok('native reverse exit',scan(inverse,marker(prev))==(23-prev,encode(prev,config(prev))))
        ok('native descending marker selects exact exit',scan(program,marker(t))[0]==23-t)
        if t:
            ok('native ascending order counterexample',scan(program[:12]+program[12:][::-1],marker(t))[0]==12)
    for t in range(12):
        initial=encode(t,config(t)); n=initial
        for k in range(12):
            n=scan(program,scan(program,n)[1])[1]
            u=(t+k+1)%12
            ok('full forward trajectory',n==encode(u,config(u)))
            if k<11: ok('no premature native return',n!=initial)
        ok('native twelve-step closure',n==initial)
        for k in range(12):
            n=scan(inverse,scan(inverse,n)[1])[1]
            u=(t-k-1)%12
            ok('full converse trajectory',n==encode(u,config(u)))
        ok('native inverse closure',n==initial)
    return dict(total=sum(counts.values()),checks=dict(counts),phase=phase,shortest_lifts=lifts,edges=sorted(sorted(e) for e in edges))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--snapshot',type=Path);args=ap.parse_args()
    data=json.loads(args.snapshot.read_text()) if args.snapshot else load(Path(__file__).resolve().parents[1])
    print(json.dumps(check(data),indent=2))
