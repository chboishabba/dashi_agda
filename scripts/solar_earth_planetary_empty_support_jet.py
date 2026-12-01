"""Right-stratum leading jet of actual planetary history, initially empty
charged population. Deposition D(s)=s² D2, fixed natural wave forcing.
Base chemistry must remain empty. This is not the mixed-positive-support
second jet: positive base current requires additional second coefficients.
No antenna, physical excitation or trajectory enclosure implied.
"""
from copy import deepcopy
import numpy as np
from scipy.linalg import solve
from solar_earth_causal_planetary_mesh import midpoint,finite
from solar_population_event import MASS,CHARGE
from solar_thermal_population_tangent import reaction_jvp
from solar_population_amplitude_event import event_amplitude_jvp
from solar_material_generator_jvp import amplitude_material_boundary_jvp

def empty_jet(planet,source,deposit_u):
    p=deepcopy(planet);src,D=map(finite,(source,deposit_u));N=len(src)
    if not N or src.shape!=(N,len(p.tubes)) or D.shape!=(N,p.n) or np.any(D<0) or np.any(p.pop!=0):
        raise ValueError('empty support chart')
    off=p.ne+p.nf
    if np.any(p.x[off:]!=0):raise ValueError('empty current')
    if np.any(np.asarray(p.mat['kinetics']['ionization_s_inv'])!=0):raise ValueError('base spontaneous ionization not licensed')
    # No base deposition/cooling. Base material stays empty; supplied
    # collision law must be continuous at base (T,0).
    xu=np.zeros_like(p.x);nu=np.zeros_like(p.pop);pu=np.zeros_like(p.pool);hu=np.zeros_like(p.heat)
    rows=[];states=[p.state()]
    mag=np.linalg.norm(p.B,axis=1);axis=np.divide(p.B,mag[:,None],out=np.tile([0.,0.,1.],(p.n,1)),where=mag[:,None]>0)
    gyro=mag[:,None]*CHARGE/MASS
    for k in range(N):
        model=p.build();J,R=model['exchange'],model['loss']
        y,m,b,_=midpoint(p.x,J,R+p.ground,p.C,p.down[0],p.dt)
        if np.any(m[off:]!=0):raise ValueError('base current not zero')
        T=p.base+p.heat/p.cap;rates=finite(p.collision_law(T,p.pop))
        # At n=0, sqrt(D_species) has slope sqrt(n_u q²/m).
        # Higher-order opening with zero first amplitude has zero forcing
        # in that slot at this order; the diagonal limit there is immaterial.
        support=nu>0
        a=amplitude_material_boundary_jvp(model,p.vol,np.zeros_like(nu),
                np.sqrt(nu*CHARGE**2/MASS),rates,np.zeros_like(rates),gyro,axis,support)
        A=a['right_limit']-p.ground-p.C@p.C.T
        dm=solve(np.eye(len(A))-p.dt*A/2,xu+p.dt*a['d_right_generator']@m/2)
        dy=2*dm-xu
        # First-order field and wave amplitudes vanish in the empty-base
        # chart: only current slots are forced at order s.
        if np.any(dy[:off]!=0) or np.any(p.C.T@dm!=0):
            raise ValueError('first amplitude leaked into base field')
        Q=p.dt*np.diag(a['right_loss'])[off:].reshape(p.n,9)
        absorbed=(Q*dm[off:].reshape(p.n,9)**2).sum(axis=1)
        for i in range(p.n):
            sl=slice(off+9*i,off+9*i+9)
            primal,d=reaction_jvp(p.pop[i],p.pool[i],T[i],0.,p.dt,p.mat['kinetics'],
                   nu[i],pu[i],hu[i]/p.cap[i],(absorbed[i]+D[k,i])/p.dt)
            r,b0,pool0=primal;dr,db,dp=d
            new=nu[i]-dr+db
            if np.any(new<0):raise ValueError('negative population coefficient')
            out,lift=event_amplitude_jvp(y[sl],p.pop[i],r,b0,p.birth[i],p.vol[i],
                       dy[sl],nu[i],dr,db,support[i],new>0)
            z=lift['state_jvp']
            # Energy coefficient u=s² from normalized-current s coefficient.
            hu[i]+=absorbed[i]+D[k,i]-p.vol[i]*((new-nu[i])@p.chem)-(z@z-dy[sl]@dy[sl])/2
            if p.heat[i]==0 and hu[i]<0:raise ValueError('unpaid leading heat coefficient')
            nu[i]=new;pu[i]=dp;dy[sl]=z
        xu=dy
        r=p.step(src[k],np.zeros(p.n),np.zeros(p.n))
        if np.any(p.pop!=0):raise ValueError('base support opened')
        states.append(p.state())
        rows.append(dict(current_s=xu[off:].copy(),population_u=nu.copy(),pool_u=pu.copy(),
                         heat_u=hu.copy(),absorbed_u=absorbed.copy(),right_support=nu>0))
    return dict(status='CONDITIONAL_EMPTY_BASE_LEADING_JET',states=states,rows=rows,
                field_first_s_zero=True,field_second_s_not_computed=True,
                collision_continuity_premise=True,physical_admission=False)

def fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    from solar_earth_planetary_history_inverse import history_replay
    p=fixture_planet(0.);p.mat['kinetics']['heater_ionization_per_J']=[.01,.01]
    N=4;src=np.zeros((N,len(p.tubes)));src[0,0]=1.
    D=np.ones((N,p.n))
    r=empty_jet(p,src,D)
    s=.001
    v=history_replay(p,src,s*s*D,np.zeros_like(D))
    for j,z in enumerate(r['rows']):
        state=v['states'][j+1]
        assert np.linalg.norm(state[-5]/s**2-z['population_u'])<1e-5
        assert np.linalg.norm(state[-3]/s**2-z['heat_u'])<1e-5
        assert np.linalg.norm(state[0][p.ne+p.nf:]/s-z['current_s'])<1e-5
    print('PASS empty-base whole history leading amplitude and material coefficients',flush=True)
if __name__=='__main__':fixture()
