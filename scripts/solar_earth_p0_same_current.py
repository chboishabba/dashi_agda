"""Same-current split of existing spatial multifluid and conservative transport.
One material cell per graph vertex, common charged species and one effective
neutral species, common cell temperature, fixed EM geometry. Conditional only.
No predictive pressure/reaction law or physical trace calibration implied.
"""
import numpy as np
from solar_earth_p0_multifluid_spatial import step as spatial_step
from solar_earth_p0_conservative_transport import step as transport_step, kinetic


def advance(model,x,q,a,force,dt,temperature,mass,charge,cv,formation,elements,
            S,extent,impulse,external,conductance,ambient,heat_control,efficiency):
    x,q,temperature,mass,charge,cv,formation=map(lambda t:np.asarray(t,float),
        (x,q,temperature,mass,charge,cv,formation))
    G=model['G']; n=model['n']; slots=model['currents']; v=len(slots); k=len(mass)
    if v!=G.shape[1] or k<2 or charge.shape!=(k,) or cv.shape!=(k,) or np.any(mass<=0) or np.any(cv<=0) or charge[-1]!=0 or np.any(charge[:-1]==0):
        raise ValueError('material coordinate support')
    N=np.empty((v,k)); P=np.empty((v,k,3)); traces=[]
    # Cell order is graph vertex order, checked explicitly, not inferred.
    for i,(pos,d,c) in enumerate(slots):
        sp=np.asarray(c['species'],float); V=c['volume_m3']
        if c['cell_id']!=i or d!=3*k or sp.shape!=(k-1,4) or not np.array_equal(sp[:,1],charge[:-1]) or not np.array_equal(sp[:,2],mass[:-1]):
            raise ValueError('species/vertex map mismatch')
        N[i]=np.r_[V*sp[:,0],V*c['rho_neutral_kg_m3']/mass[-1]]
        expected=np.repeat(N[i]*mass,3)
        if not np.allclose(model['M'][pos:pos+d,pos:pos+d],np.diag(expected),rtol=1e-12,atol=0):
            raise ValueError('stale material storage metric')
        P[i]=N[i,:,None]*mass[:,None]*x[pos:pos+d].reshape(k,3)
        traces.append(np.asarray(c['electric_trace'],float))
    capacity=N@cv
    z=spatial_step(model,x,q,a,force,dt,temperature,capacity,conductance,ambient,heat_control,efficiency)
    y=z['state']; mid=(x+y)/2; flux=np.zeros((n,k)); Pmid=np.empty_like(P)
    for i,(pos,d,c) in enumerate(slots):
        # Same signed species current used by Ampere: I=-F charge/dt.
        # Neutral transfer uses same supplied trace as a kinematic flux map;
        # it requires a physical dual-volume calibration separately.
        flux-=dt*(traces[i].T@mid[pos:pos+d].reshape(k,3).T)*N[i][None,:]
        Pmid[i]=N[i,:,None]*mass[:,None]*y[pos:pos+d].reshape(k,3)
    U=capacity*z['temperature']
    t=transport_step(N,Pmid,U,mass,charge,formation,elements,G,flux,S,extent,impulse,external)
    N1,P1=t['N'],t['P']
    if np.any(N1<=0): raise ValueError('reopen depleted species before rebuilding mass')
    T1=t['U']/(N1@cv)
    if np.any(T1<=0): raise ValueError('reopen nonpositive temperature')
    # Rebuild only the material state; caller must rebuild collision and mass
    # matrices from N1,T1 before another spatial step. No stale-metric reuse.
    y1=y.copy(); cells=[]
    for i,(pos,d,c) in enumerate(slots):
        y1[pos:pos+d]=(P1[i]/(N1[i,:,None]*mass[:,None])).ravel()
        c1=dict(c); sp=np.array(c['species'],float); sp[:,0]=N1[i,:-1]/c['volume_m3']
        c1['species']=sp; c1['rho_neutral_kg_m3']=N1[i,-1]*mass[-1]/c['volume_m3']; cells.append(c1)
    # Load and exterior charge are kept separate from actual species charge.
    effort=model['B'].T@mid[:n]
    Iport=model['B']@(model['L']@effort+model['T']@mid[model['load_slice']])-model['F']@mid[model['ni']:]
    port_dq=-dt*G.T@Iport
    mat_dq=(N1-N)@charge
    residual=z['charge']-q-mat_dq-port_dq
    # Material kinetic + thermal + chemical storage remap is counted once.
    remap=float((kinetic(N1,P1,mass)-kinetic(N,Pmid,mass)).sum()+ (t['U']-U).sum()+((N1-N)@formation).sum())
    return dict(state=y1,charge=z['charge'],temperature=T1,cells=cells,N=N1,P=P1,
                species_flux=flux,material_current=-flux@charge/dt,port_charge_change=port_dq,
                charge_residual=residual,remap_energy_residual=remap-np.sum(external),
                storage_change_J=z['storage_change_J']+remap,
                total_energy_residual=z['residual_J']+np.sum(external)-remap,
                spatial=z,transport=t,requires_reassembly=True,physical_admission=False)
