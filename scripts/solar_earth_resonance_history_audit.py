"""History-level resonance discriminators and work attribution.

No physical useful extraction port is present in Planet. This module
does not relabel a dissipative ground term or a reflected wave as useful
output, nor infer atmospheric excitation or hardware parameters.
"""
import sympy as S
import numpy as np
from solar_earth_planetary_history_inverse import history_replay

def saturation_identity():
    """Literal original reaction on a fixed activation, zero removal,
    zero spontaneous ionization, closed nontransported neutral pool.
    The survival factors compose, independent of energy subdivision.
    This is an endpoint identity conditional on the same total energy,
    not a claim that field histories absorb the same energy."""
    N,g,q,r=S.symbols('N g q r',nonnegative=True)
    c1=N*(1-S.exp(-g*q));c2=(N-c1)*(1-S.exp(-g*r))
    final=(N-c1)-c2
    assert S.simplify(c1+c2-N*(1-S.exp(-g*(q+r))))==0
    assert S.simplify(final-N*S.exp(-g*(q+r)))==0
    # Signed local birth contrast under repartition; telescopes exactly.
    return dict(created=S.factor(c1+c2),survivor=S.simplify(final),
                first_event=c1,second_event=c2)

def exact_work_delta(active,passive):
    """Exact abstract restored-ledger comparison. Inputs are rational
    work records on a common source/clock/boundary contract, not
    numerical Planet outputs. Storage change is signed. All other
    entries nonnegative; paid includes all controller expenditure.
    The useful coordinate must be independently realized by a load.
    """
    keys=('incident','paid','useful','reflected','loss','storage')
    def checked(row):
        if set(row)!=set(keys):raise ValueError('work chart')
        out={k:S.sympify(row[k]) for k in keys}
        if any(v.is_Rational is not True for v in out.values()) or any(out[k]<0 for k in keys[:-1]):
            raise ValueError('exact signed work chart')
        if out['incident']+out['paid']!=sum(out[k] for k in ('useful','reflected','loss','storage')):
            raise ValueError('work ledger')
        return out
    a,p=checked(active),checked(passive)
    if a['incident']!=p['incident']:raise ValueError('incident energy differs')
    delta={k:a[k]-p[k] for k in keys}
    net=delta['useful']-delta['paid']
    assert net==-delta['reflected']-delta['loss']-delta['storage']
    # Zero storage difference is necessary, not sufficient for return.
    return dict(net=net,delta=delta,requires_full_state_return=True,
                physical_admission=False)

def audit_history(planet,replay):
    """Numerical audit of actual native readout, not a certified
    interval history. Verify each queue edge and the separate tube,
    field/material, and exterior work faces. No positive output claim.
    """
    states,rows=replay['states'],replay['rows'];dt=planet.dt;m=len(planet.tubes)
    if len(states)!=len(rows)+1:raise ValueError('history alignment')
    checked=[]
    def check(actual,expected,label):
        a,b=np.asarray(actual),np.asarray(expected)
        if a.shape!=b.shape or not np.isfinite(a).all() or not np.isfinite(b).all() or not np.allclose(a,b,rtol=1e-8,atol=1e-12):
            raise ValueError(label)
    for k,r in enumerate(rows):
        x,y=states[k:k+2];w=r['waves']
        d0,u0=x[m+1:m+3];d1,u1=y[m+1:m+3]
        ai,ao,dl,da,ul,ua=(w[key] for key in ('exterior_in','exterior_out','downward_launch','downward_arrival','upward_launch','upward_arrival'))
        check(da,d0[0],'downward arrival');check(ua,u0[0],'upward arrival')
        check(d1,np.vstack((d0[1:],dl)),'downward flight')
        check(u1,np.vstack((u0[1:],ul)),'upward flight')
        sq=lambda v:float(np.sum(np.asarray(v)**2))
        wt=lambda v:dt*sq(v)
        check(r['incident_J'],wt(ai),'incident readout')
        check(r['outgoing_J'],wt(ao),'outgoing readout')
        check(r['tube_loss_J'],sum(r['tube_loss_by_J']),'tube loss')
        check(r['collision_internal_J'],sum(r['collision_by_cell_J']),'internal collision')
        tube_delta=np.array([(sq(y[i+1])-sq(x[i+1]))/2 for i in range(m)])
        tube_in=dt*(ai**2+ua**2);tube_out=dt*(ao**2+dl**2)
        tube_def=tube_delta+r['tube_loss_by_J']+tube_out-tube_in
        if np.any(abs(tube_def)>1e-8*np.maximum(abs(tube_delta)+r['tube_loss_by_J']+tube_out+tube_in,1e-30)):
            raise ValueError('tube work face')
        queue_delta=wt(d1)+wt(u1)-wt(d0)-wt(u0)
        queue_rhs=wt(dl)+wt(ul)-wt(da)-wt(ua)
        if abs(queue_delta-queue_rhs)>1e-8*max(wt(d1)+wt(u1)+wt(d0)+wt(u0),1e-30):
            raise ValueError('queue work face')
        # Incoming/return at the mesh are signed boundary WORK, not
        # independently produced or extracted electricity.
        mesh_net=dt*(da**2-ul**2)
        def mesh_energy(s):
            # state tail: population, neutral pool, heat, charge, div B.
            return sq(s[0])/2+float(np.sum(s[-3]))+float(np.einsum('is,i,s->',s[-5],planet.vol,planet.chem))
        mesh_delta=mesh_energy(y)-mesh_energy(x)
        mesh_rhs=float(mesh_net.sum())+r['controller_input_J']-r['driver_loss_J']-r['ground_loss_J']-r['cooling_J']
        mesh_def=mesh_delta-mesh_rhs
        # Include stored scale: subtraction of large material reservoirs
        # is a floating diagnostic, not an outward error certificate.
        scale=max(abs(mesh_energy(x))+abs(mesh_energy(y)),abs(mesh_rhs),
                  wt(da)+wt(ul),r['controller_input_J'],1e-30)
        if abs(mesh_def)>1e-8*scale:raise ValueError('field/material work face')
        exterior_def=mesh_delta+float(tube_delta.sum())+queue_delta-r['storage_delta_J']
        if abs(exterior_def)>1e-8*max(scale,abs(tube_delta).sum(),abs(queue_delta),1e-30):
            raise ValueError('storage partition')
        checked.append(dict(index=k,mesh_signed_by_port_J=mesh_net,
                            queue_delta_J=queue_delta,tube_defect_J=tube_def,
                            mesh_storage_delta_J=mesh_delta,mesh_defect_J=mesh_def,
                            storage_partition_defect_J=exterior_def,
                            useful_load_J=None))
    # For zero removal and no transport, creation monotonicity alone
    # obstructs return of a nontrivially changed population.
    return dict(rows=checked,terminal_useful_J=None,
                status='NATIVE_BOUNDARY_WORK_ONLY',physical_admission=False)

def fixture():
    from solar_population_event import reaction
    saturation_identity()
    q=dict(recombination_m3_s=[0.,0.],ionization_s_inv=[0.,0.],
           heater_ionization_per_J=[.2,.3])
    def run(energy):
        n=np.array([2.,1.,1.]);pool=np.ones(2);counts=[]
        for e in energy:
            r,c,pool=reaction(n,pool,1.,e,1.,q);n=n-r+c;counts.append(c)
        return n,pool,counts
    a=run([.25,.75]);b=run([1.,0.])
    assert np.allclose(a[0],b[0]) and np.allclose(a[1],b[1])
    assert not np.allclose(a[2][0],b[2][0])
    # Higher gross useful work can be entirely paid by the controller.
    p=dict(incident=2,paid=0,useful=1,reflected=0,loss=1,storage=0)
    a=dict(incident=2,paid=1,useful=2,reflected=0,loss=1,storage=0)
    assert exact_work_delta(a,p)['net']==0
    a=dict(a,useful=1,storage=1)
    assert exact_work_delta(a,p)['net']==-1
    print('PASS original reaction history saturation and exact signed work-difference controls',flush=True)

def native_fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    p=fixture_planet(1.);source=np.zeros((4,len(p.tubes)));source[0,0]=1.
    d=np.zeros((4,p.n));h=history_replay(p,source,d,d)
    q=audit_history(p,h)
    assert q['terminal_useful_J'] is None
    assert np.all(q['rows'][0]['mesh_signed_by_port_J']==0)
    assert np.all(q['rows'][1]['mesh_signed_by_port_J']==0)
    assert np.any(q['rows'][2]['mesh_signed_by_port_J']!=0)
    print('PASS native signed wave/queue/tube work faces; no useful port',flush=True)
if __name__=='__main__':fixture();native_fixture()
