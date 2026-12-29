#!/usr/bin/env python3
"""Johl Brown / DASHI, agent-assisted.
Independent classical integer feasibility comparator; not a C1 theorem.
Reproduce only shuffled original incidence, never supply planted partition IDs.
SciPy milp / HiGHS. Independently replay returned integer original columns.
"""
import json, time, sys
import numpy as np
import scipy
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

def sources():
    seed=3102084036
    def rnd(n):
        nonlocal seed
        seed=(seed*1664525+1013904223)&0xffffffff
        return (seed>>8)%n
    for n in [24,48,96,192]:
        for d in [6,9]:
            for t in range(4):
                C=[]; keys=set()
                for phase in range(d):
                    for trial in range(1000):
                        a=list(range(n))
                        for i in range(n-1,0,-1):
                            j=rnd(i+1); a[i],a[j]=a[j],a[i]
                        b=[tuple(sorted(a[i:i+3])) for i in range(0,n,3)]
                        if all(x not in keys for x in b): break
                    else: raise ValueError('generator exhausted')
                    keys.update(b); C.extend(b)
                for i in range(len(C)-1,0,-1):
                    j=rnd(i+1); C[i],C[j]=C[j],C[i]
                if n==192 and d==9 and t<2:
                    h=2166136261
                    for a in C:
                        for r in a: h=((h^r)*16777619)&0xffffffff
                    assert h==[1802515415,2953556593][t]
                    yield 369+t,n,C,h

def run(seed,n,C,h,limit=15):
    rows=[r for a in C for r in a]; cols=np.repeat(np.arange(len(C)),3)
    A=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,len(C)))
    t=time.monotonic()
    z=milp(np.zeros(len(C)),integrality=np.ones(len(C)),bounds=Bounds(0,1),constraints=LinearConstraint(A,1,1),options={'time_limit':limit,'mip_rel_gap':0.0})
    chosen=None
    if z.x is not None:
        y=np.rint(z.x).astype(int)
        if np.max(np.abs(z.x-y))<1e-5 and np.all((y==0)|(y==1)) and np.all(A@y==1):
            chosen=np.flatnonzero(y).tolist(); assert len(chosen)*3==n
    return {'seed':seed,'fingerprint':h,'scipy':scipy.__version__,'time_limit':limit,'elapsed_seconds':time.monotonic()-t,'solver_status':z.status,'message':z.message,'nodes':getattr(z,'mip_node_count',None),'chosen':chosen,'verified':chosen is not None}
if __name__=='__main__':
    for seed,n,C,h in sources():
        if len(sys.argv)>1 and seed!=int(sys.argv[1]): continue
        print(json.dumps(run(seed,n,C,h)),flush=True)
