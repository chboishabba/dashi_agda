"""Finite common-design catalogue, prescribed material paths, conditional only.
Periodic comparison is asymptotic, not same-initial-state finite-event work.
"""
import numpy as np
from solar_earth_p0_material_path import replay, periodic, drag_floor


def coupled_model(state_map, reference_admittance):
    from solar_earth_p0_boundary_weld import assemble, poynting_interface, wave_port
    Y=np.array(reference_admittance,float,copy=True)
    def model(q):
        i,e,faces,C=state_map(q)
        L=poynting_interface(faces,len(i[0]),len(e[0]))
        K=wave_port(C,Y)
        return assemble(i,e,L,K)
    return model


def restored_ceiling(path,dt,incident,drag,other_cost):
    """Scoped incident-energy ceiling for a restored prescribed path.
    Drag may be supplied by natural field work; this is a NET bound, not
    a lower bound on independent external controller expenditure.
    """
    path,dt,incident=map(lambda a:np.asarray(a,float),(path,dt,incident))
    if path.ndim!=2 or len(path)<2 or dt.shape!=(len(path)-1,) or incident.ndim!=2 or len(incident)!=len(dt) or not all(np.isfinite(a).all() for a in (path,dt,incident)) or np.any(dt<=0) or not np.array_equal(path[0],path[-1]) or not np.isfinite(other_cost) or other_cost<0:
        raise ValueError('restored scope')
    floor=max(drag_floor(q-path[0],drag,dt.sum()) for q in path)
    supply=float(dt@np.sum(incident**2,axis=1))
    return dict(incident=supply,drag_floor=floor,net_upper=supply-floor-other_cost,
                interval_certified=False,physical_admission=False)


def catalogue(paths,dt,scenarios):
    """Each design is one shared schedule, not scenario-wise reoptimization.
    Cost values are independent nonoverlapping per-cycle charges supplied by
    the scenario. A noncontractive case remains unresolved, never discarded.
    """
    if not paths or not scenarios: raise ValueError('empty catalogue')
    dt=np.asarray(dt,float); base=np.asarray(paths[0],float)
    if dt.ndim!=1 or not len(dt) or not np.isfinite(dt).all() or np.any(dt<=0) or base.ndim!=2 or len(base)!=len(dt)+1 or not np.array_equal(base,np.tile(base[0],(len(base),1))):
        raise ValueError('first path must be a constant negative control')
    rows=[]
    for index,path in enumerate(paths):
        path=np.asarray(path,float)
        if path.shape!=base.shape or not np.isfinite(path).all() or not np.array_equal(path[0],base[0]) or not np.array_equal(path[-1],base[0]):
            raise ValueError('common material start and return required')
        outcomes=[]; unresolved=[]; finite=[]
        for j,s in enumerate(scenarios):
            costs=np.asarray(s['other_costs'],float)
            if costs.shape!=(len(paths),) or not np.isfinite(costs).all() or np.any(costs<0):
                raise ValueError('independent cost ledger')
            args=(dt,s['incident'],s['model'],s['potential'],s['drag'],s['efficiency'],s['recovery'])
            # Also expose same-initial-state finite-event diagnostics, without
            # treating an unrestored finite trajectory as a net cycle.
            b=replay(s['initial_p'],base,*args); c=replay(s['initial_p'],path,*args)
            ceiling=restored_ceiling(path,dt,s['incident'],s['drag'],costs[index])
            finite.append(dict(scenario=j,baseline=b,candidate=c,restored_ceiling=ceiling))
            try:
                bp=periodic(base,*args); cp=periodic(path,*args)
            except ValueError as exc:
                if str(exc)!='storage-metric contraction not established': raise
                unresolved.append(j); continue
            bn=bp['net_diagnostic']-costs[0]; cn=cp['net_diagnostic']-costs[index]
            outcomes.append(dict(scenario=j,absolute=cn,incremental=cn-bn,
                baseline_periodic=bp,candidate_periodic=cp,
                baseline_finite=b,candidate_finite=c,restored_ceiling=ceiling))
        score=None if unresolved else min(min(z['absolute'],z['incremental']) for z in outcomes)
        rows.append(dict(index=index,score=score,outcomes=outcomes,unresolved=unresolved,finite=finite))
    known=[z for z in rows if z['score'] is not None]
    return dict(rows=rows,best_evaluated=max(known,key=lambda z:z['score'])['index'] if known else None,
                catalogue_complete=all(z['score'] is not None for z in rows),
                physical_admission=False,decision='INDETERMINATE')



def leverage_direction(gradient, drag, duration, radius=None):
    """Coarse local joint work optimum g*d - 4*d^T G*d/T.
    Gradient is the cycle WORK gradient (not instantaneous power).
    Only strict positive drag metric admitted; reopen free/null directions.
    Use the actual material coordinate tangent and replay full history.
    """
    g,G=np.asarray(gradient,float),np.asarray(drag,float)
    if g.ndim!=1 or not len(g) or G.shape!=(len(g),len(g)) or not all(np.isfinite(x).all() for x in (g,G)) or not np.allclose(G,G.T) or np.linalg.eigvalsh(G).min()<=0 or not np.isfinite(duration) or duration<=0:
        raise ValueError("positive common drag metric and duration required")
    z=np.linalg.solve(G,g);L=float(np.sqrt(max(0.,g@z)))
    d=duration*z/8
    if radius is not None:
        if not np.isfinite(radius) or radius<0:raise ValueError("reachable radius")
        if L*duration/8>radius:d=z*(radius/L)
    work=float(g@d);loss=drag_floor(d,G,duration)
    return dict(displacement=d,dual_sensitivity=L,linear_benefit_J=work,
                drag_floor_J=loss,linear_relaxed_increment_J=work-loss,
                physical_admission=False,local_only=True)



def joint_leverage(model, state, tangents, bins, drag, reachable_basis, duration, radius=None):
    """Pull original scattering gradients back to one reachable material chart.

    One fixed source history, same state map, same feasible direction
    across every bin. Basis columns are supplied by the existing material
    constraints, NOT inferred physical reachability. Bins carry disjoint
    work durations and power-normalized source columns. Numerical local
    proposal only; candidate must undergo original reverse_history or
    catalogue replay, restoration and independent cost checks.
    """
    from solar_earth_p0_source_backreaction import leverage
    q=np.asarray(state,float);B=np.asarray(reachable_basis,float);G=np.asarray(drag,float)
    if q.ndim!=1 or not len(q) or B.ndim!=2 or B.shape[0]!=len(q) or not B.shape[1] or G.shape!=(len(q),len(q)) or not all(np.isfinite(x).all() for x in (q,B,G)) or not np.allclose(G,G.T) or np.linalg.eigvalsh(G).min()<0 or len(tangents)!=len(q) or not bins:
        raise ValueError("common material chart")
    u=np.zeros_like(q);a=np.zeros_like(q);total=0.;ids=set()
    base=model(q)
    for row in bins:
        key=row["support_id"];dt=float(row["duration_s"])
        if not key or key in ids or not row.get("common_frame_receipt") or not np.isfinite(dt) or dt<=0:
            raise ValueError("disjoint common source support")
        ids.add(key);total+=dt
        z=leverage(base,row["incident"],row["omega"],tangents,row["efficiency"])
        u+=dt*z["useful_gradient"];a+=dt*z["admission_gradient"]
    if not np.isclose(total,duration):raise ValueError("complete duration")
    z=leverage_direction(B.T@u,B.T@G@B,duration,radius)
    d=B@z["displacement"]
    return dict(**{k:v for k,v in z.items() if k!="displacement"},
                displacement=d,proposed_state=q+d,admission_linear_change_J=float(a@d),
                useful_work_gradient=u,admission_work_gradient=a,
                physical_reachability_certified=False,restoration_certified=False)


def excursion_optimum(gain_W, duration_s, hurdle_J, drag_distance_squared=None):
    """Solve coarse held-state excursion, not an actual physical path.
    Constant driver; transition work benefit equals reference (zero
    increment); holding gives gain_W; equal straight outward/return
    segments minimize constant-metric drag 4*d²/t. No hidden extra work:
    hurdle includes passive gap, target, and ALL non-drag incremental
    costs. If omitted d², return inverse budget, not a chosen actuator.
    No assertion of physical reachability, speed or transition response.
    """
    g,T,h=map(float,(gain_W,duration_s,hurdle_J))
    if not np.isfinite([g,T,h]).all() or T<=0 or h<0:
        raise ValueError("excursion scope")
    can=g>0 and g*T>=h
    cap=(g*T-h)**2/(16*g) if can else None
    result=dict(gain_W=g,duration_s=T,hurdle_J=h,
                max_drag_distance_squared=cap,
                normalized_drag_budget=None if cap is None else cap/(g*T*T),
                ideal_zero_drag_target_possible=can,
                physical_admission=False,restoration_certified=False)
    if drag_distance_squared is not None:
        d2=float(drag_distance_squared)
        if not np.isfinite(d2) or d2<0:raise ValueError("drag distance squared")
        if g<=0:
            result.update(transition_s=None,hold_s=None,excursion_margin_J=None,
                          best_with_no_excursion_J=0.,target_possible_by_excursion=False)
        else:
            t=min(T,2*np.sqrt(d2/g));loss=0. if d2==0 else 4*d2/t
            benefit=g*(T-t)-loss
            needed=((2*np.sqrt(d2)+np.sqrt(4*d2+T*h))/T)**2
            result.update(minimum_gain_W_for_hurdle=needed,transition_s=t,hold_s=T-t,drag_floor_J=loss,
                          excursion_margin_J=benefit-h,
                          best_with_no_excursion_J=max(0.,benefit),
                          target_possible_by_excursion=benefit>=h)
    return result


def model_catalogue_inverse(rows, fractions, reference, passive_indices, duration_s,
                            target_increment_W, extra_cost_W):
    """One fixed external driver, one common receiver fraction vector.
    Rows are modeled route powers, not receiver power measurements.
    Compare every state to reference AND best declared passive state.
    No interpolation or inferred physical actuator distance.
    """
    P,f=np.asarray(rows,float),np.asarray(fractions,float)
    T,h,c=map(float,(duration_s,target_increment_W,extra_cost_W))
    if P.ndim!=2 or not P.size or f.shape!=(P.shape[1],) or not np.isfinite(P).all() or not np.isfinite(f).all() or np.min(P)<0 or np.min(f)<0 or np.max(f)>1 or not np.isfinite([T,h,c]).all() or T<=0 or h<0 or c<0:
        raise ValueError("common route support")
    if type(reference)!=int or not 0<=reference<len(P) or reference not in passive_indices or any(type(i)!=int or not 0<=i<len(P) for i in passive_indices):
        raise ValueError("passive/reference scope")
    u=P@f;best=max(float(u[i]) for i in passive_indices)
    gap=max(0.,best-u[reference])
    hurdle=T*(gap+h+c)
    candidates=[]
    for j,g in enumerate(u-u[reference]):
        z=excursion_optimum(g,T,hurdle)
        candidates.append(dict(index=j,useful_reference_W=float(u[reference]),
                               candidate_held_useful_W=float(u[j]),**z))
    return dict(passive_best_W=best,passive_gap_W=float(gap),reference_index=reference,
                candidates=candidates,physical_admission=False,
                actual_drag_and_reachability_unresolved=True)


def selftest():
    rng=np.random.default_rng(369); checks=0
    for _ in range(16):
        def make(scale):
            def states(q):
                t=q[0]; i=(np.eye(2)*(1+t*t),np.eye(2)*.5,np.zeros((2,2)),np.eye(2)*.3)
                e=(np.eye(2),np.eye(2)*.4,np.zeros((2,2)),np.zeros((2,2)))
                f=dict(face_id='fixture',area_m2=1.,normal=[0,0,1],E_trace=np.array([[1+t,0],[0,1],[0,0]]),H_trace=np.array([[0,1],[-1,0],[0,0]]))
                return i,e,[f],np.eye(2)*scale
            return coupled_model(states,np.eye(2))
        q=np.array([[0.],[.2],[.2],[0.]])
        paths=[q*0,q,q*2]; dt=np.array([.5,1.,.5]); a=rng.normal(size=(3,2))
        scenarios=[dict(incident=a,model=make(s),potential=lambda q:float(q@q)/2,drag=np.eye(1)*.01,
                        efficiency=.8,recovery=.5,initial_p=np.zeros(4),other_costs=[0.,.01,.02]) for s in (.5,1.)]
        z=catalogue(paths,dt,scenarios)
        assert z['catalogue_complete']; checks+=1
        assert z['rows'][0]['score']==0.; checks+=1
        assert z['rows'][z['best_evaluated']]['score']==max(r['score'] for r in z['rows']); checks+=1
        for r in z['rows']:
            assert r['score']==min(min(o['absolute'],o['incremental']) for o in r['outcomes']); checks+=1
            for o in r['outcomes']:
                assert o['candidate_periodic']['field_return_norm']<1e-10; checks+=1
                assert abs(o['candidate_periodic']['residual'])<1e-10; checks+=1
                assert o['absolute']<=o['restored_ceiling']['net_upper']+1e-10; checks+=1
                cp=o['candidate_periodic']; cost=scenarios[o['scenario']]['other_costs'][r['index']]
                assert np.isclose(o['absolute'],cp['natural']-cp['environment']-cp['parasitic']-cp['drag']-(cp['charged']-cp['controller'])-cost); checks+=1
    z=leverage_direction([8.],[[1.]],1.)
    assert np.allclose(z["displacement"],[1.]) and np.isclose(z["linear_relaxed_increment_J"],4.);checks+=1
    model=lambda q:tuple(np.array([[x]],float) for x in (1.,.4,0.,.6,.8+q[0]))
    tangent=[tuple(np.array([[x]],float) for x in (0.,0.,0.,0.,1.))]
    zz=joint_leverage(model,[0.],tangent,[dict(support_id="fixture",duration_s=1.,
        common_frame_receipt="fixture",incident=[[1.]],omega=.5,efficiency=1.)],[[1.]],[[1.]],1.,.1)
    assert np.linalg.norm(zz["displacement"])<=.1+1e-12 and zz["linear_relaxed_increment_J"]>=0;checks+=1
    z=excursion_optimum(16,2,16,1)
    assert z["max_drag_distance_squared"]==1 and np.isclose(z["excursion_margin_J"],0);checks+=1
    z=model_catalogue_inverse([[9,1],[8,1]],[1,1],1,[0,1],1,1,0)
    assert not any(a["ideal_zero_drag_target_possible"] for a in z["candidates"]);checks+=1
    print(f'{checks}/{checks} conditional catalogue controls PASS')

if __name__=='__main__': selftest()
