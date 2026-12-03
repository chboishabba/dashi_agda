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
    print(f'{checks}/{checks} conditional catalogue controls PASS')

if __name__=='__main__': selftest()
