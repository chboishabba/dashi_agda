#!/usr/bin/env python3
"""Exact finite collective overlap; shared IDs and consumer demand, not pairwise marginals."""
from itertools import product, combinations
import numpy as np
from check_indexed_history_overlap import WindowFactor, window, solve, phase_window


def solve_cert(A,b,n):
    """Return affine fibre or original-row contradiction coefficients."""
    A=np.asarray(A,dtype=np.int64).reshape(len(b),n)%3
    b=np.asarray(b,dtype=np.int64)%3
    M=np.column_stack((A,b,np.eye(len(b),dtype=np.int64)))
    rank=0
    for j in range(n):
        hits=np.flatnonzero(M[rank:,j])
        if not len(hits):continue
        k=rank+int(hits[0]);M[[rank,k]]=M[[k,rank]]
        M[rank]=M[rank]*M[rank,j]%3
        v=M[:,j].copy();v[rank]=0;M=(M-v[:,None]*M[rank])%3
        rank+=1
    for row in M[rank:]:
        if row[n]:
            c=row[n+1:].copy()
            assert not np.any(c@A%3) and c@b%3!=0
            return None,c
    return solve(A,b,n),None


def acquire(factors,demand=()):
    """One joint boundary image per window, including all declared consumer keys."""
    owners={}
    for i,f in enumerate(factors):
        for k in f.keys:owners.setdefault(k,[]).append(i)
    if len(set(demand))!=len(demand) or not set(demand)<=owners.keys():
        raise ValueError('invalid consumer demand')
    views=[]; offsets=[0]; private=0
    for i,f in enumerate(factors):
        if f.solution is None:return None,('local',i),0
        keys=tuple(k for k in f.keys if len(owners[k])>1 or k in demand)
        a,P,U,k=f.view(keys);views.append((keys,a,P,U));private+=k
        offsets.append(offsets[-1]+len(P))
    n=offsets[-1];rows=[];rhs=[];labels=[]
    def read(i,k):
        keys,a,P,U=views[i];j=keys.index(k);r=np.zeros(n,dtype=np.int64)
        r[offsets[i]:offsets[i+1]]=P[:,j];return a[j],r
    for k,ids in owners.items():
        if len(ids)<2:continue
        i=ids[0];a,u=read(i,k)
        for j in ids[1:]:
            b,v=read(j,k);rows.append(u-v);rhs.append(b-a);labels.append((k,i,j))
    fibre,c=solve_cert(rows,rhs,n)
    if fibre is None:return None,('boundary',tuple(zip(labels,map(int,c)))),n
    z,B=fibre
    def reopen(q):
        out={}
        for i,f in enumerate(factors):
            x=(f.solution[0]+q[offsets[i]:offsets[i+1]]@views[i][3])%3
            assert np.array_equal(f.A@x%3,f.b%3)
            for k,v in zip(f.keys,x):
                assert k not in out or out[k]==v
                out[k]=int(v)
        return out
    return (z,B,private,read,reopen,owners),None,n


def distinct_rows(P):
    rows=[]; chosen=[]
    for i,v in enumerate(P):
        r=v.copy()%3
        for p,w in rows:r=(r-r[p]*w)%3
        hits=np.flatnonzero(r)
        if len(hits):
            p=int(hits[0]);rows.append((p,r*r[p]%3));rows.sort(key=lambda x:x[0]);chosen.append(i)
    return chosen


class Deferred(Exception):pass


def consume(acquired,demand,weight,cap):
    """Exact sum over the consumer image, not the full compatible history set."""
    z,B,k,read,reopen,owners=acquired
    reads=[read(owners[t][0],t) for t in demand]
    A=np.array([r for a,r in reads],dtype=np.int64).reshape(len(reads),len(z))
    a=np.array([a for a,r in reads],dtype=np.int64)
    base=(a+A@z)%3;P=B@A.T%3;chosen=distinct_rows(P)
    rank=len(chosen);size=3**rank
    if size>cap:raise Deferred('consumer image exceeds cap')
    mult=3**(len(B)-rank+k);total=positive=negative=nonzero=0;witness=None
    for c in product(range(3),repeat=rank):
        c=np.array(c,dtype=np.int64);v=tuple((base+c@P[chosen])%3)
        w=int(weight(v));total+=mult*w;positive+=mult*max(w,0);negative+=mult*max(-w,0)
        if w:
            nonzero+=mult
            if witness is None:
                witness=reopen((z+c@B[chosen])%3)
                assert tuple(witness[t] for t in demand)==v
    return total,positive,negative,nonzero,witness,size


def explicit(windows):
    keys=tuple(dict.fromkeys(k for ks,A,b in windows for k in ks));out=[]
    for vs in product(range(3),repeat=len(keys)):
        d=dict(zip(keys,vs))
        if all(np.array_equal(A@np.array([d[k] for k in ks])%3,b%3) for ks,A,b in windows):out.append(d)
    return out


def main():
    rng=np.random.default_rng(369);good=bad=dual=local=0
    for _ in range(600):
        ws=[]
        for keys in [('a','b','p'),('b','c','q'),('c','a')]:
            A=rng.integers(0,3,(int(rng.integers(0,4)),len(keys)))
            ws.append(window(keys,A,rng.integers(0,3,len(A))))
        ref=explicit(ws);demand=('p','q');fs=[WindowFactor(w) for w in ws]
        ac,why,n=acquire(fs,demand)
        if ac is None:
            assert not ref;bad+=1;dual+=why[0]=='boundary';local+=why[0]=='local';continue
        z,B,k,read,reopen,owners=ac;assert len(ref)==3**(len(B)+k);assert reopen(z) in ref;good+=1
        weight=lambda v: (1 if v[0]==v[1] else -2) if v[0]*v[1]%3!=2 else 0
        got=consume(ac,demand,weight,9);w=[weight(tuple(x[t] for t in demand)) for x in ref]
        assert got[:4]==(sum(w),sum(max(x,0) for x in w),sum(max(-x,0) for x in w),sum(x!=0 for x in w))
        assert got[4] is None if not any(w) else got[4] in ref and weight(tuple(got[4][t] for t in demand))!=0
    print('PASS',good+bad,'collective cases;',good,'compatible;',bad,'empty;',dual,'dual boundary certificates;',local,'local failures')
    # Every proper pair is compatible and all one-coordinate projections are full.
    ws=[window(('a','b'),[[1,-1]],[0]),window(('b','c'),[[1,-1]],[0]),window(('c','a'),[[-1,1]],[1])]
    assert all(len(explicit(pair))==3 for pair in combinations(ws,2))
    ac,why,n=acquire([WindowFactor(w) for w in ws]);assert ac is None and why[0]=='boundary'
    print('PASS cyclic obstruction:',why)
    # Three overlapping windows plus a private-coordinate nonlinear consumer.
    # Every state x1..x95 is free; u is uniquely determined by consecutive x.
    fs=[WindowFactor(phase_window(a,b,g)) for a,b,g in [(0,48,{('x',0):0}),(24,72,{}),(48,96,{('x',96):0})]]
    demand=(('x',12),('x',84));ac,why,n=acquire(fs,demand);assert why is None
    z,B,k,read,reopen,owners=ac;assert len(B)+k==95
    got=consume(ac,demand,lambda v:int(v[0]*v[1]%3==1),9)
    assert got[:4]==(2*3**93,2*3**93,0,2*3**93)
    got=consume(ac,demand,lambda v:1 if v==(1,1) else -1 if v==(2,2) else 0,9)
    assert got[:4]==(0,3**93,3**93,2*3**93) and got[4] is not None
    assert all((got[4][('x',t)]+got[4][('u',t)])%3==got[4][('x',t+1)] for t in range(96))
    try:consume(ac,demand,lambda v:1,8)
    except Deferred:pass
    else:raise AssertionError('incomplete image accepted')
    old_views=[tuple(f.views.values()) for f in fs];fs[1]=WindowFactor(phase_window(24,72,{('x',48):2}))
    ac,why,n2=acquire(fs,demand);assert why is None and len(ac[1])+ac[2]==94
    assert all(next(iter(fs[i].views.values())) is old_views[i][0] for i in (0,2))
    print('PASS 96-step three-window history; boundary columns',n,'->',n2,'; 9 consumer states; signed cancellation with nonempty support; unchanged factors reused')


if __name__=='__main__':main()
