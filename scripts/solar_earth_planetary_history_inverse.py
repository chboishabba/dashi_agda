"""Whole-history inverse of actual conditional Planet model.
Fixed natural source history, shared geometry and initial state. Unknown
nonnegative supplementary deposition, not an antenna drive. No optimized
natural forcing, no extraction tap, no physical or global optimality claim.
"""
import numpy as np
from scipy.optimize import minimize
from copy import deepcopy
from solar_earth_causal_planetary_mesh import finite, inverse_event

def flat(state):return np.concatenate([np.asarray(a,float).ravel() for a in state])

def history_replay(planet,source,deposition,cooling,eta=1.,transport=None):
    """Independent forward replay of the complete state, never fit an
    isolated field and never replace initial history with a reset."""
    source,deposition,cooling=map(finite,(source,deposition,cooling))
    k=len(source)
    if not k or source.shape!=(k,len(planet.tubes)) or deposition.shape!=(k,planet.n) or cooling.shape!=deposition.shape or np.any(deposition<0) or np.any(cooling<0):
        raise ValueError('history shape/domain')
    maps=[None]*k if transport is None else list(transport)
    if len(maps)!=k:raise ValueError('transport history')
    p=deepcopy(planet);states=[p.state()];rows=[];U0=p.energy()
    for j in range(k):
        r=p.step(source[j],deposition[j],cooling[j],eta,transport_map=maps[j])
        rows.append(r);states.append(p.state())
    U1=p.energy()
    total={key:sum(row[key] for row in rows) for key in ('incident_J','outgoing_J','tube_loss_J','ground_loss_J','controller_input_J','driver_loss_J','cooling_J','storage_delta_J')}
    defect=U1-U0-total['incident_J']-total['controller_input_J']+sum(total[key] for key in ('outgoing_J','tube_loss_J','ground_loss_J','driver_loss_J','cooling_J'))
    if abs(defect)>1e-8*max(abs(U0),abs(U1),total['incident_J'],total['controller_input_J'],1e-30):raise ValueError('history ledger')
    return dict(states=states,rows=rows,total=total,defect_J=float(defect),physical_admission=False)

def selected_history(planet,source,targets,cooling,eta=1.,transport=None,deposit_cap=None):
    """Backward selected material endpoints at each actual time index,
    then independent forward replay. Full history may fail; no reset.
    targets are pre-transport populations and heat.
    """
    source,cooling=map(finite,(source,cooling));k=len(source)
    if not k or len(targets)!=k or cooling.shape!=(k,planet.n):raise ValueError('history chart')
    cap=None if deposit_cap is None else finite(deposit_cap)
    if cap is not None and (cap.shape!=cooling.shape or np.any(cap<0)):raise ValueError('deposit cap')
    maps=[None]*k if transport is None else list(transport)
    if len(maps)!=k:raise ValueError('transport history')
    p=deepcopy(planet);deposit=[];states=[p.state()]
    for j,t in enumerate(targets):
        try:r=p.step(source[j],None,cooling[j],eta,target_population=t['population'],target_heat=t['heat'],transport_map=maps[j])
        except (ValueError,AssertionError,FloatingPointError,np.linalg.LinAlgError) as e:
            return dict(status='SELECTED_HISTORY_REFUSED',step=j,reason=str(e),physical_admission=False)
        d=r['deposition_J']
        if cap is not None and np.any(d>cap[j]):return dict(status='SELECTED_DEPOSITION_CAP_REFUSED',step=j,physical_admission=False)
        deposit.append(d);states.append(p.state())
    d=np.asarray(deposit);v=history_replay(planet,source,d,cooling,eta,maps)
    if any(not np.allclose(flat(a),flat(b),rtol=1e-9,atol=1e-12) for a,b in zip(states,v['states'])):raise ValueError('independent history replay mismatch')
    return dict(v,status='CONDITIONAL_SELECTED_HISTORY',deposition_J=d)

def shooting(planet,source,cooling,base,basis,bounds,observations,return_tolerance,paid_cap,
             seeds,eta=1.,transport=None,max_evaluations=60):
    """Bounded numerical coarse shooting on declared affine deposition
    chart D=base+sum coefficient_i basis_i. Observation rows act on full
    state at named time indices; tolerances carry physical units. Full
    original state return is mandatory. No derivative claim across support
    strata, no global infeasibility inferred from failed search.
    """
    source,cooling,base,basis=map(finite,(source,cooling,base,basis))
    initial=flat(planet.state());tol=finite(return_tolerance)
    n=len(initial);k=len(source)
    if not k or base.shape!=(k,planet.n) or cooling.shape!=base.shape or basis.ndim!=3 or basis.shape[1:]!=base.shape or tol.shape!=(n,) or np.any(tol<=0) or not np.isfinite(paid_cap) or paid_cap<0:
        raise ValueError('shooting chart')
    dim=len(basis);bounds=finite(bounds)
    if bounds.shape!=(dim,2) or np.any(bounds[:,0]>bounds[:,1]) or not 0<eta<=1 or type(max_evaluations)!=int or max_evaluations<1:raise ValueError('bounded search')
    obs=[]
    for index,O,target,allowance in observations:
        O,target,allowance=map(finite,(O,target,allowance))
        if type(index)!=int or not 0<=index<=k or O.ndim!=2 or O.shape[1]!=n or target.shape!=(O.shape[0],) or allowance.shape!=target.shape or np.any(allowance<=0):raise ValueError('observation')
        obs.append((index,O,target,allowance))
    seen={};best=None;refusals=0
    def evaluate(z):
        nonlocal best,refusals
        key=tuple(float(x) for x in z)
        if key in seen:return seen[key]
        if len(seen)>=max_evaluations:raise StopIteration
        d=base+np.tensordot(z,basis,axes=1)
        paid=float(d.sum()/eta)
        if np.any(d<0) or paid>paid_cap*(1+1e-12):
            seen[key]=(1e30,None);refusals+=1;return seen[key]
        try:r=history_replay(planet,source,d,cooling,eta,transport)
        except (ValueError,AssertionError,ArithmeticError,np.linalg.LinAlgError) as e:
            seen[key]=(1e30,None);refusals+=1;return seen[key]
        states=list(map(flat,r['states']))
        errors=[(states[-1]-initial)/tol]+[(O@states[i]-target)/a for i,O,target,a in obs]
        res=np.concatenate(errors);score=float(res@res)
        sig=tuple(tuple((s[-5]>0).ravel()) for s in r['states']) # population block
        candidate=dict(coefficients=np.asarray(z).copy(),deposition_J=d,paid_J=paid,scaled_max_residual=float(np.max(abs(res))),support_signature=sig,replay=r)
        if candidate['scaled_max_residual']<=1 and (best is None or paid<best['paid_J']):best=candidate
        seen[key]=(score,candidate);return seen[key]
    for seed in seeds:
        z=finite(seed)
        if z.shape!=(dim,) or np.any(z<bounds[:,0]) or np.any(z>bounds[:,1]):raise ValueError('seed domain')
        try:
            v=evaluate(z)
            # A bounded derivative-free candidate search, not smooth-chart
            # gradient certification. Invalid histories stay refused.
            if dim and v[0]>0:
                opt=minimize(lambda x:evaluate(x)[0],z,method='Powell',bounds=bounds.tolist(),options={'maxfev':max_evaluations,'xtol':1e-6,'ftol':1e-8})
                evaluate(opt.x)
        except StopIteration:break
    if best is None:return dict(status='NO_ADMITTED_CANDIDATE_IN_SEARCH',evaluations=len(seen),refusals=refusals,physical_admission=False)
    # Reopen the winning history; full state return including queue and charge.
    r=history_replay(planet,source,best['deposition_J'],cooling,eta,transport)
    if any(not np.array_equal(flat(a),flat(b)) for a,b in zip(r['states'],best['replay']['states'])):
        # Floating replay need not be bitwise deterministic across BLAS.
        if any(not np.allclose(flat(a),flat(b),rtol=1e-12,atol=1e-15) for a,b in zip(r['states'],best['replay']['states'])):raise ValueError('candidate replay')
    states=list(map(flat,r['states']))
    if np.any(abs(states[-1]-initial)>tol) or any(np.any(abs(O@states[i]-t)>a) for i,O,t,a in obs):raise ValueError('independent target/return verification')
    return dict(best,status='CONDITIONAL_TOLERANCE_HISTORY_WITNESS',replay=r,evaluations=len(seen),refusals=refusals,global_optimum_certified=False,physical_admission=False)

def fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    p=fixture_planet(0.);n=p.n;m=len(p.tubes)
    source=np.zeros((2,m));cool=np.array([np.zeros(n),np.ones(n)])
    t=[dict(population=p.pop.copy(),heat=np.ones(n)),dict(population=p.pop.copy(),heat=np.zeros(n))]
    s=selected_history(p,source,t,cool,deposit_cap=np.ones((2,n)))
    assert s['status']=='CONDITIONAL_SELECTED_HISTORY'
    assert np.allclose(s['deposition_J'],[np.ones(n),np.zeros(n)])
    assert np.allclose(flat(s['states'][-1]),flat(p.state()))
    # Observe first heat state without selecting an antenna.
    state=p.state();off=sum(a.size for a in state[:-3]);O=np.zeros((1,len(flat(state))));O[0,off:off+n]=1
    d=s['deposition_J'];v=shooting(p,source,cool,np.zeros_like(d),d[None],[[0.,1.]],[(1,O,[float(n)],[1e-8])],np.ones(len(flat(state)))*1e-8,float(n),[[1.]],max_evaluations=2)
    assert v['status']=='CONDITIONAL_TOLERANCE_HISTORY_WITNESS'
    assert selected_history(p,source,t,cool,deposit_cap=np.zeros_like(d))['status']=='SELECTED_DEPOSITION_CAP_REFUSED'
    print('PASS selected whole history inverse, full restoration and bounded candidate replay',flush=True)
if __name__=='__main__':fixture()
