"""Exact rational outer certificates for the declared finite energy chart.
No rounded replay, global feasibility claim or antenna design. Binary
ingress is interpreted as exact rational input, not measurement precision.
"""
from fractions import Fraction as F
import numpy as np
from solar_material_interval import I, iv, expneg, survival_fraction

def q(x):return F(float(x)) if isinstance(x,(float,np.floating)) else F(x)
def sq(a):return sum((q(v)**2 for v in np.asarray(a).ravel()),F(0))
def initial_energy(p):
    dt=q(p.dt)
    return (sq(p.x)+sum(sq(z) for z in p.z))/2+dt*(sq(p.down)+sq(p.up))+sum(map(q,p.heat))+sum(q(p.vol[i])*q(p.pop[i,j])*q(p.chem[j]) for i in range(p.n) for j in range(3))

def prefix_caps(p,source,paid_cap,known_cooling=None):
    """Full nonnegative stores and outer source ledger give exact
    prefix upper, even across population support changes. Paid cap is
    total external input over horizon; no extraction or work gain assumed."""
    src=np.asarray(source);N=len(src);cap=q(paid_cap)
    if not N or src.shape!=(N,len(p.tubes)) or cap<0:raise ValueError('source chart')
    cool=[F(0)]*N if known_cooling is None else list(map(q,known_cooling))
    if len(cool)!=N or any(v<0 for v in cool):raise ValueError('cooling')
    E=initial_energy(p);result=[E];incoming=F(0);loss=F(0)
    for a,b in zip(src,cool):
        incoming+=q(p.dt)*sq(a);loss+=b
        result.append(E+incoming+cap-loss)
    return result

def quadratic_observation_cap(p,coefficient,energy_cap):
    """Linear observation of field, tube and flight coordinates ONLY.
    Coefficients on charge/population/heat are refused. Cauchy bound in
    the actual normalized energy metric (queues have dt, not 1/2).
    """
    a=np.asarray(coefficient);states=p.state();sizes=[v.size for v in states]
    if a.shape!=(sum(sizes),):raise ValueError('observation chart')
    pieces=np.split(a,np.cumsum(sizes)[:-1]);m=len(p.tubes)
    if any(np.any(x!=0) for x in pieces[m+3:]):raise ValueError('non-energy-coordinate observation')
    U=q(energy_cap)
    if U<0:return dict(status='EMPTY_ENERGY_PREFIX')
    dual=2*sum(sq(x) for x in pieces[:m+1])+(sq(pieces[m+1])+sq(pieces[m+2]))/q(p.dt)
    return dict(status='EXACT_CONDITIONAL_OUTER',observation_squared_cap=U*dual)

def reject_observation(p,coefficient,target,tolerance,energy_cap):
    t,eps=q(target),q(tolerance)
    if eps<0:raise ValueError('tolerance')
    r=quadratic_observation_cap(p,coefficient,energy_cap)
    if r['status']=='EMPTY_ENERGY_PREFIX':return r
    lower=max(F(0),abs(t)-eps)
    return dict(r,excluded=lower**2>r['observation_squared_cap'])

def reaction_box(pop,pool,temp,total_deposit,dt,kinetics):
    """Enclose original two-ion reaction across zero support, independent
    of derivative. All arguments are intervals or exact binary points.
    Uses existing outward rational exponential bounds; only reaction
    counts enclosed, not field/current/thermal state or entire trajectory."""
    n=list(map(iv,pop));N=list(map(iv,pool));T=iv(temp);D=iv(total_deposit);h=q(dt)
    if len(n)!=3 or len(N)!=2 or T.lo<=0 or D.lo<0 or h<=0 or any(x.lo<0 for x in n+N):raise ValueError('reaction box')
    alpha,k,g,Q=[list(map(q,kinetics.get(key,[0,0]))) for key in ('recombination_m3_s','ionization_s_inv','heater_ionization_per_J','activation_temperature_K')]
    if any(len(x)!=2 or min(x)<0 for x in (alpha,k,g,Q)):raise ValueError('rate chart')
    ions=[];pools=[]
    for i in range(2):
        r=n[i+1]*survival_fraction(h*alpha[i]*n[0]);available=N[i]+r
        rate=k[i]*expneg(iv(Q[i])/T)+g[i]*D/h
        a=available*survival_fraction(h*rate)
        # Avoid dependency-induced negative interval endpoints.
        ions.append((n[i+1]-r+a).nonnegative())
        pools.append((available-a).nonnegative())
    return [ions[0]+ions[1],*ions],pools

def fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    p=fixture_planet(0.);source=np.zeros((2,len(p.tubes)));a=np.zeros(sum(v.size for v in p.state()));a[0]=1
    caps=prefix_caps(p,source,1)
    assert caps==[0,1,1] and reject_observation(p,a,2,0,caps[-1])['excluded']
    assert not reject_observation(p,a,1,0,caps[-1])['excluded']
    n,N=reaction_box([0,0,0],[1,1],1,I(F(0),F(1)),1,dict(heater_ionization_per_J=[1,1]))
    assert n[0].lo==0 and n[0].hi>=1 and N[0].hi>=1
    print('PASS exact conditional energy outer and zero-support reaction box',flush=True)
if __name__=='__main__':fixture()
