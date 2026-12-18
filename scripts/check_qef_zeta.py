#!/usr/bin/env python3
"""Original C3 donor, antipodal character pencil, and retained macro paths.
Uses check_qef_geometry's actual-source loader and integer FRACTRAN compiler.
The pentagram is a selected donor-path quotient, not a uniform C5 action.
"""
import argparse, json
from collections import Counter
from itertools import product
from pathlib import Path
from check_qef_geometry import load, cls, TRIT, native_program, scan


def check(data):
    counts = Counter()
    def ok(label, condition):
        assert condition, label
        counts[label] += 1
    trits = (-1, 0, 1)
    points = tuple(product(trits, repeat=2))
    chart = {s: (TRIT[a], TRIT[b]) for s, a, b in data['chart']}
    orbit = dict(data['orbit'])
    seq = tuple(chart[orbit[f't{i}']] for i in range(12))
    config = lambda t: tuple(seq[(t+4*j)%12] for j in range(3))
    add = lambda a, b: tuple((x+y+1)%3-1 for x,y in zip(a,b))
    anti = lambda a: tuple(-x for x in a)
    mirror = lambda a: (a[0], -a[1])
    phase = lambda a: tuple(x%3 for x in a)
    mask = lambda p: tuple(x%3==0 for x in (p[0],p[1],sum(p),p[0]-p[1]))
    for n in (1,2,3):
        words = tuple(product(trits, repeat=n))
        ok('rank orbit count',len({min(x,anti(x)) for x in words})==(3**n+1)//2)
        for w in words:
            ok('C3 tensor chart inverse',tuple((x+1)%3-1 for x in phase(w))==w)
            ok('C3 tensor conjugation',phase(anti(w))==tuple((-x)%3 for x in phase(w)))
    for p,q in product(points,repeat=2):
        ok('four-character mask complete', (mask(p)==mask(q))==(cls(p)==cls(q)))
        ok('character inversion', phase(add(anti(p),anti(q)))==tuple((-x)%3 for x in phase(add(p,q))))
    for p in points:
        ok('pencil incidence',sum(mask(p))==(4 if p==(0,0) else 1))
        for a,b in product(trits,repeat=2):
            u,v=(a,0),(0,b)
            ok('coordinate commuting square',add(add(p,u),v)==add(add(p,v),u))
        q=add(p,(1,-1))
        ok('diagonal scalar neutrality',sum(q)%3==sum(p)%3 and q!=p)
        ok('diagonal reciprocal',add(q,(-1,1))==p)
    # The exact supplied class cycle comes from the original six-step half.
    first=(2,3,4,5,6,8); second=(8,9,10,11,0,2)
    ok('attached cycle',tuple(cls(seq[t]) for t in first)==('C','A','D+','B','D-','C'))
    ok('mirror cycle',tuple(cls(seq[t]) for t in second)==('C','A','D-','B','D+','C'))
    for path in (first,second):
        for a,b in zip(path,path[1:]):
            n=(b-a)%12
            ok('macro retains native duration',n in (1,2))
            if n==2:
                d=tuple(y-x for x,y in zip(seq[a],seq[b]))
                ok('shortcut is native diagonal',abs(d[0])==abs(d[1])==1)
                ok('actual intermediate corner',seq[(a+1)%12] in ((seq[a][0],seq[b][1]),(seq[b][0],seq[a][1])))
        ok('five macros six native steps',sum((b-a)%12 for a,b in zip(path,path[1:]))==6)
    ok('selected neutral closure',add(seq[6],(1,-1))==seq[8] and sum(seq[6])%3==sum(seq[8])%3)
    ok('scalar cannot recover closure state',seq[6]!=seq[8])
    macro={a:b for path in (first,second) for a,b in zip(path,path[1:])}
    reverse={b:a for a,b in macro.items()}
    encode,_,program,inverse=native_program(config,data['primes'])
    for t in macro:
        ok('macro inverse',reverse[macro[t]]==t)
        n=encode(t,config(t)); u=t
        for k in range(10):
            v=macro[u]
            for _ in range((v-u)%12): n=scan(program,scan(program,n)[1])[1]
            ok('full native integer macro replay',n==encode(v,config(v)))
            u=v
            if k==4:
                ok('five macros mirror full configuration',u==(t+6)%12 and config(u)==tuple(mirror(p) for p in config(t)) and config(u)!=config(t))
        ok('ten macros full closure',u==t and n==encode(t,config(t)))
        for k in range(10):
            v=reverse[u]
            for _ in range((u-v)%12): n=scan(inverse,scan(inverse,n)[1])[1]
            ok('full native integer reverse replay',n==encode(v,config(v)))
            u=v
        ok('ten inverse macros full closure',u==t and n==encode(t,config(t)))
    # The two native halves form the ten-state class x temporal-sheet chart.
    first_half=set(first[:-1]); second_half=set(second[:-1])
    chart10={t:(cls(seq[t]),int(t in second_half)) for t in macro}
    unchart={v:k for k,v in chart10.items()}
    ok('ten pointed labels complete',len(unchart)==10 and set(unchart)==set(product(('C','A','B','D+','D-'),range(2))))
    ok('centre completion separates native phases',chart10[2]==('C',0) and chart10[8]==('C',1))
    ok('class-only macro obstruction',cls(seq[3])==cls(seq[9]) and cls(seq[macro[3]])!=cls(seq[macro[9]]))
    ok('half is not strict spatial antipode',seq[3]==seq[9] and seq[3]!=anti(seq[9]))
    for t in macro:
        ok('ten chart readback',unchart[chart10[t]]==t)
        ok('mirror half flip',chart10[(t+6)%12][1]==1-chart10[t][1])
        u=t
        for k in range(10):
            u=macro[u]
            ok('pointed least return',(u==t)==(k==9))
    active=lambda t,r:(t+4*r)%12 in macro
    step=lambda t,r:(macro.get((t+4*r)%12,(t+4*r)%12)-4*r)%12
    back=lambda t,r:(reverse.get((t+4*r)%12,(t+4*r)%12)-4*r)%12
    ok('single chart not C3-stable',3 in macro and 7 not in macro)
    ok('no common macro duration even at shared boundary',step(0,0)==2 and step(0,1)==1)
    for t in range(12):
        ok('three role admission profile',sum(active(t,r) for r in range(3))==(3 if t%2==0 else 2))
        for r in range(3):
            u=step(t,r)
            ok('role macro inverse',back(u,r)==t and step(back(t,r),r)==t)
            ok('C3 role admission square',active((t+4)%12,r)==active(t,(r+1)%3))
            ok('C3 role transport square',step((t+4)%12,r)==(step(t,(r+1)%3)+4)%12)
            if active(t,r):
                label=chart10[(t+4*r)%12]
                ok('role pointed phase readback',(unchart[label]-4*r)%12==t)
                n=encode(t,config(t))
                for _ in range((u-t)%12): n=scan(program,scan(program,n)[1])[1]
                ok('role macro native replay',n==encode(u,config(u)))
    # No one fixed C3 translation can realize the five-class path.
    for d in points:
        ok('no constant translation realizes cycle',not all(add(seq[a],d)==seq[b] for a,b in zip(first,first[1:])))
    return dict(total=sum(counts.values()), checks=dict(counts), first=first, second=second, orbit=seq, masks={cls(p):mask(p) for p in points})


if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--snapshot',type=Path); args=ap.parse_args()
    data=json.loads(args.snapshot.read_text()) if args.snapshot else load(Path(__file__).resolve().parents[1])
    print(json.dumps(check(data),indent=2))
