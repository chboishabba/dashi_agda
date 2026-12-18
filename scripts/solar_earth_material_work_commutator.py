"""Exact reduced endpoint/work noncommutation and native comparison.

Abstract dimensionless passive scattering example; not a model of
physical atmospheric actuation, directional propagation or a collector.
Native comparison is readout-only and never reclassifies dissipation.
"""
import sympy as S
import numpy as np
from solar_earth_resonance_history_audit import exact_work_delta,audit_history
from solar_earth_planetary_history_inverse import history_replay

def reaction_fraction(n,s):
    """Normalized single neutral precursor; exact survival fraction.
    Corresponds to zero-removal original reaction with exp(-g Q)=s.
    No empirical rate or physical deposit inferred."""
    n,s=map(S.Rational,(n,s))
    if not 0<=n<=1 or not 0<s<=1:raise ValueError('fraction chart')
    return 1-(1-n)*s

def scattering(n,u):
    """Declared memoryless abstract lossless two-port, rational field
    amplitudes. The second port is an ideal matched terminal, not a
    native ground boundary. Both waves are explicitly retained."""
    n,u=map(S.Rational,(n,u))
    if not 0<=n<=1:raise ValueError('material fraction')
    T=S.Matrix([[1-n*n,2*n],[2*n,n*n-1]])/(1+n*n)
    assert T.T*T==S.eye(2)
    out=T*S.Matrix([u,0])
    assert out.dot(out)==u*u
    return dict(incident=u*u,reflected=out[0]**2,useful=out[1]**2)

def material_work_square(n,s,u):
    """Readout before/after identical transition, with both endpoints
    retained. Work is not a function of final material alone."""
    n1=reaction_fraction(n,s)
    early=scattering(n1,u);late=scattering(n,u)
    D={k:early[k]-late[k] for k in early}
    assert D['incident']==0 and D['reflected']+D['useful']==0
    return dict(endpoint=n1,early=early,late=late,residual=D)

def exact_history(survivals,source,paid,formation):
    """Abstract reaction first, then independent lossless scattering.
    paid contains supplied positive rational work; formation is an
    abstract chemical energy per normalized birth. Excess paid input
    stored as heat, not discarded. No recombination/reset or thermal
    feedback. This is NOT the native ordering or calibrated kinetics.
    Equal survival schedules can be compared only with an independently
    declared common work contract."""
    if not len(survivals)==len(source)==len(paid) or not len(source):
        raise ValueError('history shape')
    f=S.Rational(formation)
    if f<0:raise ValueError('formation')
    n=heat=S.S.Zero;rows=[]
    totals=dict(incident=S.S.Zero,paid=S.S.Zero,useful=S.S.Zero,
                reflected=S.S.Zero,loss=S.S.Zero,storage=S.S.Zero)
    for s,u,p in zip(survivals,source,paid):
        n1=reaction_fraction(n,s);p=S.Rational(p)
        h=p-f*(n1-n)
        if p<0 or h<0:raise ValueError('unpaid material transition')
        heat+=h
        r=scattering(n1,u)
        r.update(paid=p,storage=p,loss=S.S.Zero)
        assert r['incident']+r['paid']==r['reflected']+r['useful']+r['storage']
        for k in totals:totals[k]+=r[k]
        rows.append(dict(material=n1,heat=heat,work=r));n=n1
    assert totals['storage']==f*n+heat
    return dict(rows=rows,material=n,heat=heat,total=totals,
                full_return=(n==0 and heat==0),physical_admission=False)

def compare_native(planet,source,first,second,cooling):
    """Same native initial state and exterior history, two supplied
    deposition histories. Compare actual work readouts, no search.
    Equality of paid totals or return is NOT assumed. Ground loss is
    dissipation; terminal useful output is unidentified."""
    histories=[history_replay(planet,source,d,cooling) for d in (first,second)]
    audits=[audit_history(planet,h) for h in histories]
    a,b=histories
    delta={k:a['total'][k]-b['total'][k] for k in a['total']}
    if not np.isclose(delta['incident_J'],0.,rtol=0,atol=1e-12):raise ValueError('source identity')
    residual=delta['storage_delta_J']-delta['controller_input_J']+sum(delta[k] for k in ('outgoing_J','tube_loss_J','ground_loss_J','driver_loss_J','cooling_J'))
    scale=max(*(abs(v) for h in histories for v in h['total'].values()),1e-30)
    if abs(residual)>1e-8*scale:raise ValueError('difference ledger')
    return dict(delta=delta,defect_J=residual,
        endpoint_difference=[float(np.linalg.norm(x-y)) for x,y in zip(a['states'][-1],b['states'][-1])],
        mesh_work_difference=[x['mesh_signed_by_port_J']-y['mesh_signed_by_port_J'] for x,y in zip(audits[0]['rows'],audits[1]['rows'])],
        terminal_useful_J=None,physical_admission=False)

def fixture():
    R=S.Rational
    q=material_work_square(0,R(1,2),1)
    assert q['endpoint']==R(1,2)
    assert q['residual']['useful']==R(16,25)
    # Same total reaction exposure, same paid total and identical
    # endpoint chemistry + heat. Choose the source only as abstract
    # algebraic test data, not a physical timing/control recommendation.
    a=exact_history([R(1,2),1],[1,0],[1,0],1)
    b=exact_history([1,R(1,2)],[1,0],[0,1],1)
    assert a['material']==b['material']==R(1,2)
    assert a['heat']==b['heat']==R(1,2)
    d=exact_work_delta(a['total'],b['total'])
    assert d['net']==R(16,25) and d['delta']['reflected']==-R(16,25)
    assert d['delta']['storage']==0 and not a['full_return'] and not b['full_return']
    # Reverse ordering reverses the signed contrast, no universal gain.
    assert exact_work_delta(b['total'],a['total'])['net']==-R(16,25)
    print('PASS abstract material/work noncommutation, endpoint equality and return refusal',flush=True)

def native_fixture():
    from solar_earth_causal_planetary_mesh import fixture_planet
    p=fixture_planet(1.)
    source=np.zeros((2,len(p.tubes)));d=np.zeros((2,p.n))
    a=d.copy();b=d.copy();a[0]=.1;b[1]=.1
    r=compare_native(p,source,a,b,d)
    assert r['terminal_useful_J'] is None
    assert np.isclose(r['delta']['controller_input_J'],0.)
    assert np.isclose(r['delta']['storage_delta_J'],0.)
    assert all(v<1e-10 for v in r['endpoint_difference'])
    # Null source, frozen kinetics: no fabricated signed field work.
    assert all(np.all(v==0) for v in r['mesh_work_difference'])
    print('PASS native paired history work partition and source-off null',flush=True)
if __name__=='__main__':fixture();native_fixture()
