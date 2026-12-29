"""Exact finite material-history reachability on explicit spatial cells.
Counts and joules, not density or nominal angular quadrature. Conservative
pair/neutral transport and thermal transport supplied by same mesh model.
No assertion that arbitrary deposits are reachable by real antennas.
"""
import sympy as S
from solar_earth_atmospheric_state_fibre import q

def vec(x,n):
    v=S.Matrix(list(map(q,x)))
    if v.rows!=n or any(a<0 for a in v):raise ValueError('nonnegative cell state')
    return v

def conservative(P,n):
    P=S.Matrix(P).applyfunc(q)
    if P.shape!=(n,n) or any(x<0 for x in P) or any(sum(P[:,j])!=1 for j in range(n)):
        raise ValueError('closed transport chart')
    return P

def history(pairs,heat,total,volume,ion_energy,steps,eta=1):
    """Exact inverse for declared target material history.
    Each cell one neutral-pair species, uniform ion energy per pair required
    across connected transport (otherwise explicit reaction work needed).
    P transports charged AND neutral counts conservatively; thermal transport
    separately. No kinetic/advection work inferred: a reduced count chart.
    Removed pairs release chemical store to heat; all absorbed/natural
    deposition is separate once-only energy delivered to material.
    Controller deposit computed by energy closure, bounded per cell.
    No forced heat removal beyond supplied nonnegative cooling.
    """
    n=len(pairs)
    if not n or not steps:raise ValueError('empty history')
    x,h,t,V,e=map(lambda a:vec(a,n),(pairs,heat,total,volume,ion_energy))
    eta=q(eta)
    if min(V)<=0 or min(e)<=0 or len(set(e))!=1 or not 0<eta<=1 or any(a>b for a,b in zip(x,t)):
        raise ValueError('material chart')
    initial=(x.copy(),h.copy(),t.copy());rows=[];cost=S.S.Zero
    for k,s in enumerate(steps):
        P=conservative(s['transport'],n);K=conservative(s['thermal_transport'],n)
        xp=P*x;tp=P*t;hp=K*h
        r=vec(s['removed'],n);y=vec(s['target_pairs'],n);g=vec(s['target_heat'],n)
        cool=vec(s['cooling'],n);nat=vec(s['natural'],n);absorb=vec(s['absorbed'],n);cap=vec(s['deposition_cap'],n)
        birth=y-xp+r
        if any(a>b for a,b in zip(r,xp)) or any(a>b for a,b in zip(y,tp)) or any(a<0 for a in birth):
            return dict(status='REFUSED_SELECTED_POPULATION_HISTORY',step=k,physical_admission=False)
        # All energies are absolute J; no multiplication of already integrated
        # work by area again. Chemical transport conserves sum because e fixed.
        chemical=e.multiply_elementwise(y-xp)
        deposit=g-hp+chemical+cool-nat-absorb
        if any(a<0 or a>b for a,b in zip(deposit,cap)):
            return dict(status='REFUSED_SELECTED_DEPOSITION_HISTORY',step=k,required=deposit,physical_admission=False)
        old=sum(h)+e.dot(x);new=sum(g)+e.dot(y)
        assert new-old==sum(nat)+sum(absorb)+sum(deposit)-sum(cool)
        # This is minimum input for this exact deposit and efficiency, not
        # global optimization over histories or a physical RF deposition law.
        paid=sum(deposit)/eta;cost+=paid
        rows.append(dict(pairs=y,neutral=tp-y,heat=g,density=y.multiply_elementwise(V.applyfunc(lambda a:1/a)),
                         births=birth,removed=r,controller_deposition=sum(deposit),controller_input=paid,
                         driver_loss=paid-sum(deposit),natural=sum(nat),absorbed=sum(absorb),cooling=sum(cool)))
        x,h,t=y,g,tp
    restored=all(a==b for a,b in zip(initial,(x,h,t)))
    return dict(status='CONDITIONAL_HISTORY',rows=rows,restored=restored,
                controller_deposition=sum(r['controller_deposition'] for r in rows),
                controller_input=cost,physical_admission=False)

def fixture():
    I=[[1,0],[0,1]];P=[[0,1],[1,0]]
    def step(T,r,y,g,nat,absorb,cap,cool):
        return dict(transport=T,thermal_transport=T,removed=r,target_pairs=y,target_heat=g,
                    natural=nat,absorbed=absorb,deposition_cap=cap,cooling=cool)
    a=step(P,[0,0],[0,2],[0,0],[0,0],[0,2],[0,0],[0,0])
    b=step(P,[1,0],[1,0],[0,0],[0,0],[0,0],[0,0],[2,0])
    # one extra pair created at ion energy 2, then recombines and cools
    r=history([1,0],[0,0],[3,3],[1,1],[2,2],[a,b])
    assert r['status']=='CONDITIONAL_HISTORY' and r['restored'] and r['controller_input']==0
    a['absorbed']=[0,0]
    assert history([1,0],[0,0],[3,3],[1,1],[2,2],[a])['status']=='REFUSED_SELECTED_DEPOSITION_HISTORY'
    print('PASS conservative material transport, paid state reachability and restored material controls',flush=True)
if __name__=='__main__':fixture()
