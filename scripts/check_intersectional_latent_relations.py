#!/usr/bin/env python3
from itertools import combinations, product
from collections import defaultdict
from pathlib import Path
import sys, re
# Exact readback of Getenet source-accounting owner, blob 01c79589...
TABLE = [tuple(map(int,x)) for x in ['1000000','0000000','0120000','0100000','1000000','0000001','1100000','1100000','1001000','1000000','1000000','1000000','0000000','0100000','0000000']]
# 0 = not assessed, 1 = author-reported pending, 2 = scoped unmeasured.
if len(sys.argv) > 1:
    src=Path(sys.argv[1]).read_text()
    parts=re.findall(r'^  (\w+) : StudyPart getenetStudy$',src,re.M)
    axes=re.findall(r'^  (\w+) : CandidateAxis$',src,re.M)
    status={'sourceReportedPendingReview':1,'unmeasuredForQuestion':2}
    rows={(p,a):status[v] for p,a,v in re.findall(r'^partAxisAssessment (\w+) (\w+) =\s*World\.(\w+)',src,re.M) if p in parts and a in axes}
    assert [tuple(rows.get((p,a),0) for a in axes) for p in parts]==TABLE
def signatures(t):
    return list(map(tuple,t)), list(zip(*t))
def partition(rows):
    groups=defaultdict(list)
    for i,row in enumerate(rows): groups[row].append(i)
    return tuple(tuple(v) for v in groups.values())
def minimal_panels(rows):
    full=partition(rows)
    for k in range(len(rows[0])+1):
        valid=[c for c in combinations(range(len(rows[0])),k) if partition([tuple(r[i] for i in c) for r in rows])==full]
        if valid:return k,valid
r,c=signatures(TABLE)
assert len(set(r))==7 and len(set(c))==6
assert all(TABLE[i][j]==TABLE[k][l] for i,k in product(range(15),repeat=2) for j,l in product(range(7),repeat=2) if r[i]==r[k] and c[j]==c[l])
print('part classes',partition(r),'axis classes',partition(c))
print('minimum row panels',minimal_panels(r)); print('minimum column panels',minimal_panels(c))
assert minimal_panels(r)==(5,[(0,1,2,3,6)])
assert minimal_panels(c)[0]==4 and len(minimal_panels(c)[1])==7
splits=defaultdict(int)
for i,j in product(range(15),range(7)):
    if TABLE[i][j]!=0:continue
    for v in (1,2):
        t=[list(x) for x in TABLE];t[i][j]=v
        rr,cc=signatures(t)
        splits[(len(set(rr)),len(set(cc)))]+=1
print('one-cell hypothetical updates',dict(splits));assert sum(splits.values())==178
assert dict(splits)=={(7,6):49,(8,6):75,(8,7):48,(7,7):6}
# Abstract candidate-operation recovery from a complete 4-coordinate cube:
# arbitrary identifiers; discover essential support using single flips.
cube=list(product(range(2),repeat=4))
counts=defaultdict(int); checks=0
for mask in range(256):
    def q(x):return (mask>>(x[0]*4+x[1]*2+x[2]))&1
    support=tuple(i for i in range(4) if any(q(x)!=q(x[:i]+(1-x[i],)+x[i+1:]) for x in cube))
    counts[len(support)]+=1
    for k in range(5):
        for cols in combinations(range(4),k):
            d={};ok=True
            for x in cube:
                key=tuple(x[i] for i in cols); y=q(x)
                if key in d and d[key]!=y:ok=False
                d[key]=y
            assert ok==(set(support)<=set(cols));checks+=1
assert dict(counts)=={0:2,1:6,2:30,3:218}
assert checks==4096
print('support discovery',dict(counts),checks,'subset tests')
parity=[x for x in product(range(2),repeat=3) if sum(x)%2==0]
odd=[x for x in product(range(2),repeat=3) if sum(x)%2==1]
for ij in combinations(range(3),2):assert sorted(tuple(x[i] for i in ij) for x in parity)==sorted(tuple(x[i] for i in ij) for x in odd)
assert set(parity).isdisjoint(odd)
print('PASS third-order parity collision')

changed_support=0
triple_nonzero=0
def qmask(m,x):return (m>>x)&1
def support3(m):return tuple(i for i in range(3) if any(qmask(m,x)!=qmask(m,x^(1<<i)) for x in range(8)))
for m in range(256):
    coeff=sum((-1)**(3-x.bit_count())*qmask(m,x) for x in range(8))
    triple_nonzero+=coeff!=0
    for k in range(8):
        alt=m^(1<<k)
        assert all(qmask(m,x)==qmask(alt,x) for x in range(8) if x!=k)
        changed_support+=support3(m)!=support3(alt)
assert (changed_support,triple_nonzero)==(608,186)
print('2048 missing-corner completion pairs;',changed_support,'change recovered support;',triple_nonzero,'nonzero third-order coefficients')
