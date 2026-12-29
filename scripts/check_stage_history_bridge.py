from collections import Counter
from itertools import product
E={(0,1),(1,2),(2,3),(3,4),(4,5),(4,1),(5,6),(5,3),(5,0),(6,7),(6,6),(7,8),(8,9),(9,9),(9,10),(10,11),(10,1)}
A=(0,1,2,3,4,1,2,3,4,5,6)
B=(0,1,2,3,4,5,6,6,6,6,6)
checks=Counter()
def check(name, condition):
    assert condition,name
    checks[name]+=1
for t in range(12):
    h,b=divmod(t,2)
    check('hex readback',2*h+b==t)
    check('Mobius and parity',2*((h+3)%6)+b==(t+6)%12)
    check('C3 role and residue',2*((h+2)%6)+b==(t+4)%12 and (t+4)%12%4==t%4)
    check('p13 exponent successor',pow(2,(t+1)%12,13)==2*pow(2,t,13)%13)
    check('p13 exponent third',pow(2,(t+4)%12,13)==pow(2,4,13)*pow(2,t,13)%13)
    check('p13 exponent half',pow(2,(t+6)%12,13)==pow(2,6,13)*pow(2,t,13)%13)
    check('macro mirror membership', (t not in (1,7))==((t+6)%12 not in (1,7)))
check('p13 units',len({pow(2,t,13) for t in range(12)})==12)
check('unique sink',set(range(12))-{a for a,b in E}=={11})
for k in range(1,12):
    check('no nonzero translation automorphism',{((a+k)%12,(b+k)%12) for a,b in E}!=E)
for h in [A,B]:
    for edge in zip(h,h[1:]):check('history step',edge in E)
check('terminal collision',len(A)==len(B)==11 and A[-1]==B[-1]==6 and A[5]!=B[5])
check('no direct residual bypass',(7,9) not in E and (7,8) in E and (8,9) in E)
# Compute exact history counts by endpoint, compare with explicit paths for small lengths.
def step(c):
    d=Counter()
    for a,b in E:d[b]+=c[a]
    return +d
c=Counter({0:1}); paths=[(0,)]
for t in range(11):
    check('DP vs enumeration',c==Counter(p[-1] for p in paths))
    if t<10:paths=[p+(b,) for p in paths for a,b in sorted(E) if a==p[-1]];c=step(c)
print('checks',dict(checks),'total',sum(checks.values()),'length10 endpoints',dict(sorted(c.items())))
# Chronological windows [0,6],[4,8],[6,10] use same actual shared path variables.
windows=[(0,6),(4,8),(6,10)]
def local_paths(l,r):
    q=[(0,)] if l==0 else [(a,) for a in range(12)]
    for _ in range(r-l):q=[p+(b,) for p in q for a,b in sorted(E) if a==p[-1]]
    return set(q)
local=[local_paths(l,r) for l,r in windows]
joined=set()
for x,y in product(local[0],local[1]):
    if x[4:7]!=y[:3]:continue
    xy=x+y[3:]
    for z in local[2]:
        if xy[6:9]==z[:3]:joined.add(xy+z[3:])
check('three actual overlapping windows',joined==set(paths))
print('window sizes',list(map(len,local)),'joined',len(joined),'total',sum(checks.values()))
