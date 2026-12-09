"""Restricted nonlinear thermal-neutral-Maxwell cycle; no physical admission.
Fixed mesh, B, densities and storage metrics; collision laws supplied per cell.
Temperature-dependent momentum relaxation is a conditional material law.
"""
import numpy as np


def step(M,J,x,temperature,cells,source,port,load,efficiency,heat_control,dt):
    from solar_earth_p0_backreaction import neutral_cell
    M,J,x,temperature,source,port,load,heat_control=map(lambda a:np.asarray(a,float),
        (M,J,x,temperature,source,port,load,heat_control))
    if not all(np.isfinite(a).all() for a in (M,J,x,temperature,source,port,load,heat_control)) or not np.isfinite([dt,efficiency]).all() or dt<=0 or not 0<=efficiency<=1:
        raise ValueError('invalid state')
    if M.shape!=J.shape or M.shape!=(len(x),len(x)) or source.shape!=x.shape or port.shape[0]!=len(x) or load.shape!=(port.shape[1],)*2:
        raise ValueError('coordinate mismatch')
    if not np.allclose(M,M.T) or np.linalg.eigvalsh(M).min()<=0 or not np.allclose(J,-J.T) or not np.allclose(load,load.T) or np.linalg.eigvalsh(load).min()<0:
        raise ValueError('invalid energy geometry')
    if temperature.shape!=heat_control.shape or temperature.shape!=(len(cells),) or np.any(temperature<=0) or np.any(heat_control<0):
        raise ValueError('invalid thermal state')
    H=np.zeros_like(M); Q=J.copy(); local=[]; ids=set()
    for c,T in zip(cells,temperature):
        if c['cell_id'] in ids: raise ValueError('duplicate cell')
        ids.add(c['cell_id'])
        sp=np.array(c['species_at_reference'],float); beta=np.asarray(c['collision_exponent'],float)
        T0=float(c['reference_K']); tmin,tmax=c['temperature_range_K']
        if not np.isfinite([T0,tmin,tmax]).all() or not 0<tmin<=T0<=tmax or not tmin<=T<=tmax or beta.shape!=(len(sp),) or not np.isfinite(beta).all():
            raise ValueError('unpaid material range')
        sp[:,3]*=(T/T0)**beta
        h,j,_=neutral_cell(c['B_T'],sp,c['electric_trace'],c['neutral_trace'],c['volume_m3'])
        # Injection maps electric and mechanical coordinates into shared state;
        # magnetic and receiver storage coordinates are not dissipative here.
        P=np.asarray(c['joint_trace'],float)
        if P.shape!=(len(h),len(x)) or not np.isfinite(P).all(): raise ValueError('joint trace')
        h=P.T@h@P; j=P.T@j@P
        H+=h; Q+=j; local.append(h)
    R=port@load@port.T; A=Q-H-R
    y=np.linalg.solve(M-dt*A/2,(M+dt*A/2)@x+dt*source)
    v=(x+y)/2
    deposit=np.array([dt*v@h@v for h in local]); receiver=float(dt*v@R@v)
    C=np.array([c['heat_capacity_J_K'] for c in cells],float)
    k=np.array([c['thermal_conductance_W_K'] for c in cells],float)
    env=np.array([c['environment_K'] for c in cells],float)
    if not all(np.isfinite(a).all() for a in (C,k,env)) or np.any(C<=0) or np.any(k<0) or np.any(env<=0): raise ValueError('thermal metric')
    # Backward Euler heat exchange, actual signed export. Positive controller
    # heat is external work and is charged, not natural input.
    T1=(C*temperature+deposit+dt*heat_control+dt*k*env)/(C+dt*k)
    if any(not c['temperature_range_K'][0]<=t<=c['temperature_range_K'][1] for c,t in zip(cells,T1)):
        raise ValueError('reopen material law outside supplied validity range')
    export=float(dt*k@(T1-env)); control=float(dt*heat_control.sum()); natural=float(dt*v@source)
    storage=float((y@M@y-x@M@x)/2+C@(T1-temperature))
    useful=efficiency*receiver; parasitic=(1-efficiency)*receiver
    return dict(state=y,temperature=T1,natural_J=natural,control_J=control,
                useful_J=useful,parasitic_J=parasitic,thermal_export_J=export,
                storage_change_J=storage,residual_J=natural+control-useful-parasitic-export-storage,
                material_heat_J=float(deposit.sum()),physical_admission=False)


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    q=1.602176634e-19
    cell=dict(cell_id='fixture',species_at_reference=[[1e11,-q,9.109e-31,1000.],[1e11,q,2.656e-26,20.]],
        collision_exponent=[.5,-.2],reference_K=300.,temperature_range_K=[200.,1000.],
        B_T=[0,0,5e-5],electric_trace=np.eye(3),neutral_trace=np.eye(3),volume_m3=1.,
        joint_trace=np.eye(6),heat_capacity_J_K=10.,thermal_conductance_W_K=.3,environment_K=300.)
    for _ in range(64):
        X=rng.normal(size=(6,6)); M=X.T@X+np.eye(6); J=X-X.T
        x=rng.normal(size=6); port=rng.normal(size=(6,2)); source=rng.normal(size=6)
        T=np.array([rng.uniform(280,320)]); ctl=np.array([rng.uniform(0,1)])
        r=step(M,J,x,T,[cell],source,port,np.eye(2),.7,ctl,.05)
        worst=max(worst,abs(r['residual_J'])); assert abs(r['residual_J'])<1e-10; checks+=1
        assert r['useful_J']>=0 and r['parasitic_J']>=0; checks+=1
        assert r['material_heat_J']>=-1e-12; checks+=1
        assert np.isclose(r['control_J'],.05*ctl.sum()); checks+=1
    print(f'{checks}/{checks} synthetic coupled thermal controls PASS; max residual {worst:.3g} J')



def cycle(model,forcing,dt,heat_control,other_cost_J):
    # Same prescribed source sequence for paired comparison; state-dependent
    # source replenishment is not implied by matching input arrays.
    F=np.asarray(forcing,float); dt=np.asarray(dt,float); heat_control=np.asarray(heat_control,float)
    if F.ndim!=2 or not len(F) or dt.shape!=(len(F),) or heat_control.shape!=(len(F),len(model["cells"])) or not np.isfinite(other_cost_J) or other_cost_J<0:
        raise ValueError("cycle support or costs")
    x0=np.asarray(model["state"],float); T0=np.asarray(model["temperature"],float)
    x=x0.copy(); T=T0.copy()
    sums={k:0. for k in ("natural_J","control_J","useful_J","parasitic_J","thermal_export_J","storage_change_J","residual_J","material_heat_J")}
    for f,h,c in zip(F,dt,heat_control):
        result=step(model["M"],model["J"],x,T,model["cells"],f,model["port"],model["load"],model["efficiency"],c,h)
        x,T=result["state"],result["temperature"]
        for k in sums: sums[k]+=result[k]
    sums.update(state_return_norm=float(np.linalg.norm(x-x0)),
                temperature_return_norm_K=float(np.linalg.norm(T-T0)),
                final_state=x,final_temperature=T,
                net_diagnostic_J=sums["useful_J"]-sums["control_J"]-other_cost_J,
                physical_admission=False,restoration_certified=False)
    return sums

def matched(baseline,candidate,forcing,dt,base_control,candidate_control,base_cost,candidate_cost):
    for k in ("M","J","state","temperature"):
        if not np.array_equal(np.asarray(baseline[k]),np.asarray(candidate[k])):
            raise ValueError("initial physical state or coordinate basis mismatch "+k)
    # Same cell-level material law and thermal domain; candidate differences
    # are receiver and control, not a silently pre-paid initial material state.
    if len(baseline["cells"])!=len(candidate["cells"]):
        raise ValueError("cell count mismatch")
    for a,b in zip(baseline["cells"],candidate["cells"]):
        if set(a)!=set(b) or any(not np.array_equal(a[k],b[k]) for k in a):
            raise ValueError("unpaid material-law difference")
    b=cycle(baseline,forcing,dt,base_control,base_cost)
    c=cycle(candidate,forcing,dt,candidate_control,candidate_cost)
    return dict(baseline=b,candidate=c,incremental_diagnostic_J=c["net_diagnostic_J"]-b["net_diagnostic_J"],
                decision="INDETERMINATE",physical_admission=False)

if __name__=='__main__': selftest()
