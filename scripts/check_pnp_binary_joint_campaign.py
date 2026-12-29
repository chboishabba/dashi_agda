"""Exact binary interval and original-source regressions; run with local Python.
No donor work is hidden: source campaign explicitly disables optional donors
to isolate the actual cap-only observer and refinement receiver.
"""
from pnp_binary_joint_bounds import *
from check_pnp_binary_support_endpoint import direct,ContinuationAllowance,accepts
from itertools import product
from random import Random
from collections import Counter
import json

def contrast(a,b):return (2*a-b,2*b-a,-a-b)
def members(lo,hi,cap,ml=0,mu=None):
    return [(a,b) for a,b in product(range(cap+1),repeat=2) if ml<=a+b<=(2*cap if mu is None else mu) and all(l<=x<=u for l,x,u in zip(lo,contrast(a,b),hi))]
def extrema(P):
    if not P:return None
    return (tuple(min(p[d] for p in P) for d in (0,1)),tuple(max(p[d] for p in P) for d in (0,1)),min(map(sum,P)),max(map(sum,P)))
def box(rng,a,b):
    d=contrast(a,b)
    return tuple(Q(x)-Q(rng.randrange(17),rng.choice((1,2,3))) for x in d),tuple(Q(x)+Q(rng.randrange(17),rng.choice((1,2,3))) for x in d)
def make_cell(box):return ((),((1,),),(),0,(0,),Q(1),*box)
def axis_set(P,d):return {sum(p) for p in P if not p[d]}

def arithmetic():
    rng=Random(369179); C=Counter()
    for i in range(18000):
        cap=rng.randrange(1,12);a,b=rng.randrange(cap+1),rng.randrange(cap+1);lo,hi=box(rng,a,b)
        ml=rng.randrange(2*cap+2);mu=rng.randrange(ml,2*cap+3)
        P=members(lo,hi,cap,ml,mu)
        assert joint_child_bounds(lo,hi,ml,mu,cap)==extrema(P)
        C['joint_boxes']+=1
        for d in (0,1):
            U=max(0,floor(-lo[2]));R=axis_set(members(lo,hi,U),d)
            assert axis_interval(lo,hi,d)==((min(R),max(R)) if R else None)
            if R:assert R==set(range(min(R),max(R)+1))
            C['axis_boxes']+=1
    for i in range(4000):
        n=rng.randrange(1,5);boxes=[box(rng,rng.randrange(3),rng.randrange(3)) for _ in range(n)]
        cells=list(map(make_cell,boxes));ledger=BinaryAxisLedger()
        for c in cells:ledger.account(c,1)
        P={(0,0)}
        for l,u in boxes:
            S=members(l,u,max(0,floor(-l[2])))
            P={(a+c,b+d) for a,b in P for c,d in S}
        A=ledger.bounds()
        for d in (0,1):
            R=axis_set(P,d);assert A[d]==((min(R),max(R)) if R else None)
            if R:assert R==set(range(min(R),max(R)+1))
        C['axis_products']+=1
        lo=tuple(sum(x[0][d] for x in boxes) for d in range(3));hi=tuple(sum(x[1][d] for x in boxes) for d in range(3))
        cap=max(max(p) for p in P);ml=1;mu=max(map(sum,P));base=joint_child_bounds(lo,hi,ml,mu,cap)
        z,q=conditional_child_bounds(lo,hi,ml,mu,True,cap,A)
        assert z==((0,0) in P)
        positive={p for p in P if sum(p)>0}
        if positive:
            assert q is not None
            L,U,l,u=q
            for a,b in positive:assert L[0]<=a<=U[0] and L[1]<=b<=U[1] and l<=a+b<=u
            d=safe_direction(q)
            if d is not None:assert all(p[d]>0 for p in positive)
            if d is not None and safe_direction(base) is None:C['additional_choices']+=1
        j=rng.randrange(n);ledger.account(cells[j],-1);fresh=BinaryAxisLedger()
        for k,c in enumerate(cells):
            if k!=j:fresh.account(c,1)
        assert ledger.bounds()==fresh.bounds();ledger.account(cells[j],1);assert ledger.bounds()==A
        C['rollback']+=2
    for bad in [((),((1,),),(),0,(0,),Q(-1),(0,0,0),(0,0,0)),((),((1,), (1,)),(),0,(0,1),Q(1),(0,0,0),(0,0,0))]:
        try:BinaryAxisLedger().account(bad,1)
        except ValueError:C['admission_refusals']+=1
        else:raise AssertionError('binary admission')
    return dict(C)

OPT=dict(component_width=None,boundary_width=None,syndrome_budget=0,normal_budget=0,dual_budget=0,phase_budget=0,mobius_budget=0,prefix_budget=0,patch_budget=0,trellis_budget=0)
ARMS=[('legacy',{}),('joint',dict(joint=True,cellwise=False)),('axes',dict(joint=True,cellwise=True))]

def sources():
    rng=Random(369180);C=Counter();large=[]
    for t in range(600):
        n=rng.randrange(1,9);F=tuple(tuple((i+1)*rng.choice((-1,1)) for i in rng.sample(range(n),rng.randrange(min(n,4)+1))) for _ in range(rng.randrange(9)))
        if t%4==0:F=tuple((i+1,(i+1)%n+1) for i in range(n))
        rows=tuple(tuple(rng.randrange(3) for _ in range(n)) for _ in range(t%3));target=tuple(rng.randrange(3) for _ in rows)
        if t%5==0:
            x=tuple(rng.randrange(2) for _ in range(n));target=tuple(sum(a*b for a,b in zip(r,x))%3 for r in rows)
        S=[x for x in product((0,1),repeat=n) if accepts(F,x) and tuple(sum(a*b for a,b in zip(r,x))%3 for r in rows)==target]
        C['sources']+=1;C['assignments']+=1<<n;C['inhabited']+=bool(S)
        for split in (0,1,4):
            results={}
            for name,kw in ARMS:
                ledger=ContinuationAllowance(0);s,x,R=direct(F,n,ledger,rows,target,split_budget=split,cell_options=OPT,**kw)
                assert s!='EMPTY' or not S
                assert s!='WITNESS' or x in S
                assert ledger.left==0 and not ledger.charges
                json.dumps(R)
                W=S
                for r in R:
                    c=tuple(sum(x[r['i']]==d for x in W) for d in (0,1));m=sum(c)
                    assert r['parent'][0]<=m<=r['parent'][1]
                    assert all(l<=v<=u for l,v,u in zip(r['lo'],c,r['hi']))
                    if name!='legacy':
                        p=r['positive']
                        if m:
                            assert p is not None and p[2]<=m<=p[3] and all(l<=v<=u for l,v,u in zip(p[0],c,p[1]))
                        else:assert r['zero_possible']
                        A=r.get('axes')
                        if A is not None:
                            for d in (0,1):
                                if c[d]==0:assert A[d] is not None and A[d][0]<=m<=A[d][1]
                    d=r['chosen']
                    if d is not None:
                        assert not W or c[d]>0
                        if name!='legacy' and m:
                            hat=Q(*r['normalized_hat']);assert abs(hat-Q(c[0]-c[1],m))<1
                            assert (hat>0)==(d==0)
                            C['strict_contrast']+=1
                        W=[x for x in W if x[r['i']]==d]
                    C['receipt_checks']+=1
                C[name+'_'+str(split)+'_'+s]+=1;C['receiver_runs']+=1;C[name+'_cells']+=ledger.baseline_cells
                results[name]=(s,x,len(R))
            if results['axes'][0]=='WITNESS' and results['joint'][0]=='UNKNOWN':C['axes_extra_witness']+=1
    for n in (4,8,16,32,64,128):
        F=tuple((1,-i) for i in range(2,n+1))+((-1,*range(2,n+1)),)
        row={'n':n}
        for name,kw in ARMS:
            B=ContinuationAllowance(0);s,x,R=direct(F,n,B,split_budget=1,cell_options=OPT,**kw)
            assert s==('WITNESS' if name=='axes' else 'UNKNOWN')
            if name=='axes':assert x==(0,)*n and sum(r['splits'] for r in R)==1 and R[0]['axes'][0] is None
            row[name]=(s,B.baseline_cells,len(R))
        large.append(row)
    G=((2,3),(2,-3),(-2,3),(-2,-3));F=((1,-2),(1,-3))+tuple((-1,*c) for c in G)
    s,x,R=direct(F,3,ContinuationAllowance(0),split_budget=1,cell_options=OPT,joint=True)
    assert s=='WITNESS' and x==(0,0,0)
    return dict(counts=dict(C),guarded_family=large)

if __name__=='__main__':print(json.dumps(dict(arithmetic=arithmetic(),sources=sources()),sort_keys=True))
