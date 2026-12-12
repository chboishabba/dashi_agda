"""JMD/DASHI: dyadic inverse refinement and finite robust consumer selection.
Reuse the original chart coefficient and Rouche certificate owners.
Classical complex inverse bounds and finite decision-tree optimization retained.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def scale(a,k):return a[0]*k,a[1]*k
def sq(a):return a[0]**2+a[1]**2
def divide(a,b):return scale(mul(a,(b[0],-b[1])),1/sq(b))


def dyadic_proposal(A,h,w,steps=4,iterations=16,seed=None):
    """All proposal arithmetic is rational; acceptance is independent."""
    def rnd(z):return A.make(z).c
    def evaluate(z):
        v=d=(Q(0),Q(0))
        for a in reversed(h):
            d=rnd(add(mul(d,z),v));v=rnd(add(mul(v,z),a.c))
        return v,d
    z=seed if seed is not None else (Q(0),Q(0))
    targets=[w.c] if seed is not None else [scale(w.c,Q(j,steps)) for j in range(1,steps+1)]
    for k,target in enumerate(targets):
        for _ in range(iterations):
            v,d=evaluate(z);r=sub(v,target)
            goal=Q(1,2**(A.bits if k==len(targets)-1 else 24))
            if sq(r)<=goal or not sq(d):break
            step=divide(r,d)
            accepted=False
            for j in range(32):
                p=rnd(sub(z,scale(step,Q(1,2**j))))
                if sq(p)<1 and sq(sub(evaluate(p)[0],target))<sq(r):
                    z=p;accepted=True;break
            if not accepted:break
    return z


def refine_stage(A,h,w,tolerance,certificate,grid_level=0,seed=None):
    """One bounded stage; a fair unbounded schedule is described below."""
    z=dyadic_proposal(A,h,w,seed=seed)
    for j in range(12):
        c=certificate(A,h,w,z,tolerance/2**j)
        if c is not None:return c
    if grid_level:
        d=2**grid_level
        for a,b in product(range(-d+1,d),repeat=2):
            z=(Q(a,d),Q(b,d))
            if sq(z)>=1:continue
            for j in range(grid_level+1):
                c=certificate(A,h,w,z,tolerance/2**j)
                if c is not None:return c
    return None


def reconstruct_refined(drivers,target,tolerance=Q(1,10**30),stages=((128,256,0),(256,512,0)),seed=None):
    from check_loewner_chart_admission import (validate,admitted_algebraic,Arithmetic,Ball,chart_coefficients,certify)
    drivers=validate(drivers)
    if not isinstance(tolerance,Q) or tolerance<=0:raise ValueError('positive rational tolerance required')
    if isinstance(target,Ball):
        if len(target.c)!=2 or not all(isinstance(x,Q) for x in target.c) or not isinstance(target.e,Q) or target.e<0:raise ValueError('rational ball required')
    else:target=admitted_algebraic(target)
    for N,bits,grid in stages:
        if not all(isinstance(x,int) for x in (N,bits,grid)) or N<2 or bits<64 or grid<0:raise ValueError('invalid stage')
        A,h=chart_coefficients(drivers,N,bits)
        w=target if isinstance(target,Ball) else Arithmetic(bits).alg(target)
        c=refine_stage(A,h,w,tolerance,certify,grid,seed)
        if c is not None:return 'inside',c
    return 'unknown','inverse refinement budget'


def fair_stages(max_levels=None):
    """Dovetail degree, precision and exhaustive dyadic grid independently."""
    if max_levels is not None and (not isinstance(max_levels,int) or max_levels<0):
        raise ValueError('invalid fair level budget')
    level=0
    while max_levels is None or level<max_levels:
        for d in range(level+1):
            for p in range(level-d+1):
                g=level-d-p
                yield 2+d,64+16*p,1+g
        level+=1


def reconstruct_fair(drivers,target,tolerance=Q(1,10**7),max_levels=4,max_n=128):
    """Exact algebraic interior target only; None is an unbounded fair schedule.
    The supervised entry point is the operational budget owner.
    """
    from check_loewner_chart_admission import validate,admitted_algebraic,chart_range
    from check_loewner_algebraic_phase import boundary_roots,chart_factors
    drivers=validate(drivers);target=admitted_algebraic(target)
    status=chart_range(drivers,chart_factors(drivers,boundary_roots(drivers)),target,max_n)
    if status!='inside':return status,None
    return reconstruct_refined(drivers,target,tolerance,stages=fair_stages(max_levels))


def normalized_history_diameter(cert):
    """All C(g(rw))/r, 0<r<=1, for the certified target ball."""
    from check_loewner_chart_admission import normup
    R=normup(cert['center'])+cert['radius']
    if R>=1 or cert['margin']<=0:raise ValueError('admitted certificate required')
    m=(1-R)/(1+R)**3
    return 8*cert['target'].e/m


def directional_ball_interval(center,radius,coordinate,noise=Q(0),bits=128):
    """Original homogeneous C(a,b) on a Cartesian uncertainty ball."""
    from math import isqrt
    if coordinate not in (0,1) or noise<0 or radius<0:raise ValueError('readout admission')
    d=1<<bits;t=isqrt(3*d*d)
    lo,hi=Q(d,t+1),Q(d,t)
    k=(lo+hi)/2;x,y=center;a,b=x+k*y,2*k*y
    err=2*radius+abs(y)*(hi-lo)
    center=max(a,b)-max(b if coordinate==0 else a,0)
    error=2*err+noise
    return center-error,center+error


def directional_interval(cert,coordinate,noise=Q(0),bits=128):
    """Original physical inverse receipt to directional report interval."""
    if cert['margin']<=0:raise ValueError('readout admission')
    return directional_ball_interval(cert['center'],cert['radius'],coordinate,noise,bits)


def action_from_chart_balls(A,h,targets,r,coordinate,cost,noise,epsilon,certificate):
    from check_loewner_chart_admission import Ball
    if not 0<r<=1 or cost<=0:raise ValueError('contraction/cost admission')
    rows=[]
    for w in targets:
        c=refine_stage(A,h,Ball(scale(w.c,r),r*w.e),epsilon,certificate)
        if c is None:return None
        rows.append(directional_interval(c,coordinate,noise))
    return cost,rows


def report_children(rows,active):
    """Every possible scalar report yields one exact compatibility subset.
    Intervals already include observation noise; endpoints are inclusive.
    """
    ends=sorted({Q(v) for i in active for v in rows[i]})
    probes=ends+[(a+b)/2 for a,b in zip(ends,ends[1:])]
    return tuple(sorted({tuple(i for i in active if rows[i][0]<=r<=rows[i][1]) for r in probes}-{()}))


def plan(consumer,actions,tolerance):
    """Minimum worst-case cost in the declared interval-report model.
    consumer[i] encloses the selected scalar q on candidate i.
    actions[j]=(positive cost, report interval per candidate).
    No independence/realizability assertion beyond this conservative model.
    """
    def exact(v):
        if not isinstance(v,(int,Q)) or isinstance(v,bool):raise ValueError('exact rational planner data required')
        return Q(v)
    consumer=[tuple(exact(v) for v in row) for row in consumer]
    actions=[(exact(c),[tuple(exact(v) for v in row) for row in rows]) for c,rows in actions]
    tolerance=exact(tolerance)
    n=len(consumer)
    if not n or tolerance<0 or any(l>u for l,u in consumer):raise ValueError('consumer admission')
    if any(c<=0 or len(rows)!=n or any(l>u for l,u in rows) for c,rows in actions):raise ValueError('action admission')
    @lru_cache(None)
    def solve(active,available):
        if max(consumer[i][1] for i in active)-min(consumer[i][0] for i in active)<=tolerance:return Q(0),None,()
        best=None
        for j in available:
            cost,rows=actions[j];children=report_children(rows,active)
            if active in children:continue # worst-case no progress; omitting cannot increase worst-case cost
            tail=tuple(k for k in available if k!=j)
            branches=[solve(c,tail) for c in children]
            if any(b is None for b in branches):continue
            value=cost+max(b[0] for b in branches)
            if best is None or value<best[0]:best=(value,j,tuple(zip(children,branches)))
        return best
    return solve(tuple(range(n)),tuple(range(len(actions))))


def main():
    import sympy as S
    from check_loewner_chart_admission import Ball
    D=[(S.S.One,S.S.One)]
    # Independently known physical preimages of the actual one-driver chart.
    for z in (S.Rational(1,4),-S.Rational(1,4),S.Rational(1,5)+S.I/5):
        w=z/(1+z)**2
        status,c=reconstruct_refined(D,w,Q(1,2**100),((128,256,0),))
        assert status=='inside' and c['radius']<=Q(1,2**100)
        a,b=map(Q,z.as_real_imag());assert sq(sub((a,b),c['center']))<c['radius']**2
    D2=[(S.S.One,S.S.One),(S.I,S.Integer(2))]
    status,c=reconstruct_refined(D2,S.Rational(1,8)+S.I/32,Q(1,2**100),((128,256,0),))
    assert status=='inside' and c['margin']>0
    w=Ball((Q(1,8),Q(1,32)),Q(1,2**120))
    status,c=reconstruct_refined(D,w,Q(1,2**90),((128,256,0),))
    assert status=='inside' and normalized_history_diameter(c)<Q(1,2**110)
    assert reconstruct_refined(D,Ball(w.c,Q(1,10)),Q(1,2**90),((32,128,0),))[0]=='unknown'
    # Overlapping outcomes: endpoints cannot be dropped. Two cheap actions
    # close every branch; a costly direct measurement is unnecessary.
    consumer=[(Q(i),Q(i)) for i in range(4)]
    actions=[(Q(1),[(0,0),(0,0),(1,1),(1,1)]),
             (Q(1),[(0,0),(1,1),(0,0),(1,1)]),
             (Q(3),[(i,i) for i in range(4)])]
    p=plan(consumer,actions,Q(0));assert p[0]==2
    assert plan(consumer,[(Q(1),[(0,1),(1,2),(2,3),(3,4)])],Q(0)) is None
    assert report_children([(Q(0),Q(1)),(Q(1),Q(2))],(0,1))==((0,),(0,1),(1,))
    assert plan([(Q(0),Q(1,4)),(Q(1,8),Q(1,2))],[],Q(1,2))[0]==0
    from check_loewner_chart_admission import chart_coefficients,certify
    A,h=chart_coefficients(D2,72,160)
    targets=[Ball((Q(1,8),Q(s,32)),Q(1,2**50)) for s in (-1,1)]
    consumer=[(w.c[1]-w.e,w.c[1]+w.e) for w in targets]
    actions=[action_from_chart_balls(A,h,targets,r,0,c,Q(1,2**30),Q(1,2**36),certify)
             for r,c in ((Q(1,2),Q(1)),(Q(1),Q(2)))]
    assert all(a is not None for a in actions)
    p=plan(consumer,actions,Q(1,2**40));assert p is not None and p[0]==1
    # Fair finite prefixes cover every degree/precision/grid triple at its level.
    stages=list(fair_stages(5))
    assert len(stages)==35 and len(set(stages))==35
    assert (4,80,2) in stages
    assert reconstruct_fair(D,S.S.Zero,Q(1,10**6),max_levels=1)[0]=='inside'
    assert reconstruct_fair(D,S.Rational(1,2),max_levels=1)[0]=='outside'
    assert reconstruct_fair(D,S.Rational(1,8),max_levels=0)[0]=='unknown'
    print('PASS fair enumeration and interior/outside/empty-budget controls')
    print('PASS 4 arbitrary-precision point inverses; one uncertainty ball and one refusal; 4 finite robust acquisition controls; 4 physical readout intervals and costed closure')
if __name__=='__main__':main()
