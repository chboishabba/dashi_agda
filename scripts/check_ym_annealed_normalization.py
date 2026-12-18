"""Exact finite regression for annealed normalized correction on actual replicas.
Finite probability algebra only; not continuous Wilson integration or mass gap.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

rng = Random(369)
checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Cyclotomic rationals a+b*z, z*z+z+1=0.
def add(x,y): return x[0]+y[0], x[1]+y[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1]
def scale(x,k): return x[0]*k,x[1]*k
Z = [(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(-1))]
def ft(xs,k):
    out=(Q(0),Q(0))
    for j,x in enumerate(xs): out=add(out,scale(Z[(-k*j)%3],x/3))
    return out

for trial in range(96):
    states=list(product(range(2),repeat=2))
    weights={s:Q(rng.randrange(1,20)) for s in states}
    total=sum(weights.values()); p={s:w/total for s,w in weights.items()}
    pu=[sum(p[u,v] for v in range(2)) for u in range(2)]
    pv=[sum(p[u,v] for u in range(2)) for v in range(2)]
    F=[Q(rng.randrange(-8,9)) for _ in range(2)]
    M=[Q(rng.randrange(-8,9)) for _ in range(2)]
    ef=sum(pu[u]*F[u] for u in range(2)); em=sum(pv[v]*M[v] for v in range(2))
    cov=sum(p[u,v]*F[u]*M[v] for u,v in states)-ef*em
    delta=[]; m=[]
    for u in range(2):
        nu=[p[u,v]/pu[u] for v in range(2)]
        r=[pv[v]/nu[v] for v in range(2)]
        check(sum(nu[v]*r[v] for v in range(2))==1)
        m.append(sum(nu[v]*M[v] for v in range(2)))
        delta.append(sum(nu[v]*(r[v]-1)*M[v] for v in range(2)))
        check(delta[u]==em-m[u])
    check(sum(pu[u]*delta[u] for u in range(2))==0)
    check(sum(pu[u]*F[u]*delta[u] for u in range(2))==-cov)
    pair=sum(pu[u]*pu[w]*(F[u]-F[w])*(m[u]-m[w])/2 for u,w in product(range(2),repeat=2))
    check(pair==cov)
    # Triple copy of the actual joint law. A common rough flag is a symmetric
    # event on the triple, not a conditioning/replacement of the reference law.
    bad_state=states[trial%4]
    acc=Q(0); good_acc=Q(0); prob_bad=Q(0)
    for ss in product(states,repeat=3):
        w=p[ss[0]]*p[ss[1]]*p[ss[2]]
        fs=[F[u] for u,v in ss]; ms=[M[v] for u,v in ss]
        phase=add(mul(ft(fs,1),ft(ms,2)),mul(ft(fs,2),ft(ms,1)))
        direct=sum(f*m for f,m in zip(fs,ms))/3-sum(fs)*sum(ms)/9
        check(phase==(direct,0))
        acc+=w*direct
        if bad_state in ss: prob_bad+=w
        else: good_acc+=w*direct
    check(3*acc/2==cov)
    check(abs(3*(acc-good_acc)/2)<=3*max(map(abs,F))*max(map(abs,M))*prob_bad)

# A strictly positive joint law can have exploding normalized density moment
# while the actual original-replica correction is bounded and remains nonzero.
for n in range(2,101):
    rho=1-Q(1,n)
    p={(u,v):(1+rho*u*v)/4 for u,v in product((-1,1),repeat=2)}
    r={(u,v):1/(4*w) for (u,v),w in p.items()}
    check(sum(p[s]*r[s]**2 for s in p)==1/(1-rho*rho))
    check(sum(p[s]*(r[s]-1)*s[0]*s[1] for s in p)==-rho)
    check(sum(p[s]*s[0]*s[1] for s in p)==rho)

print(f'{checks} exact rational/cyclotomic assertions PASS')
