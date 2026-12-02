"""Whole planetary target geometry, before antenna/extraction design.
Exact finite complex algebra and bounded density feasibility. No physical
calibration, global MHD or time-varying phasor validity implied.
"""
import sympy as S
from solar_earth_upstream_receiver_weld import split,upstream_exact,target_sheet_fibre,h,zero
from solar_earth_atmospheric_state_fibre import bounded_witness,q
from solar_earth_atmospheric_history_fibre import history
from solar_endpoint_inverse_fibre import minimum_cost_fibre

def effective_source(T,m,YB,u):
    U,V,W,R=split(T,m);YB,u=map(S.Matrix,(YB,u));I=S.eye(R.rows)
    if YB.shape!=R.shape or u.rows!=m or h(YB).is_positive_semidefinite is not True:
        raise ValueError('lower or source chart')
    F=I+R
    if F.det().is_zero is not False:raise ValueError('singular feedback chart')
    Z=(I-R)*F.inv()+YB;d=2*F.inv()*W*u;H=h(Z).applyfunc(S.simplify)
    # Semidefinite/dark modes need their own quotient; do not regularize.
    if H.is_positive_definite is not True:raise ValueError('strict metric not admitted')
    centre=H.inv()*d/2;radius2=S.simplify(S.trace(d.H*H.inv()*d)/4)
    return dict(Z=Z,d=d,H=H,centre=centre,radius2=radius2)

def outer_target(T,m,YB,u,E,Q,beta):
    """All passive sheets satisfy ellipsoid; Q>=0 is field observation
    quadratic, beta H>=Q supplied and checked. For lower inward work use
    Q=Herm(YB), beta=1 if certified. Not a useful-load bound by itself."""
    f=effective_source(T,m,YB,u);E,Q=map(S.Matrix,(E,Q));beta=q(beta)
    H,centre,r2=f['H'],f['centre'],f['radius2']
    if E.shape!=centre.shape or Q.shape!=H.shape or Q!=Q.H or Q.is_positive_semidefinite is not True or beta<0 or (beta*H-Q).is_positive_semidefinite is not True:
        raise ValueError('observation domination')
    dist=S.simplify(S.trace((E-centre).H*H*(E-centre)))
    sheet_work=S.simplify(S.re(S.trace(E.H*(f['d']-f['Z']*E))))
    assert zero(sheet_work-r2+dist)
    cap=S.simplify((S.sqrt(S.trace(centre.H*Q*centre))+S.sqrt(beta*r2))**2)
    observed=S.simplify(S.trace(E.H*Q*E))
    if (r2-dist).is_nonnegative is True:assert (cap-observed).is_nonnegative is True
    return dict(f,inside=(r2-dist).is_nonnegative is True,dist2=dist,
                sheet_work=sheet_work,observation=observed,observation_cap=cap)

def material_target(T,m,YB,u,E,base,atoms,neutrality,upper,initial,vertex_budget=20000):
    """Joint target-to-density inverse on one fixed temperature/frequency
    slice. YI=base+sum n_j atom_j. Atoms include actual thickness and
    spatial projection/normalization; no identification from quadrature.
    Each atom is a passive species conductivity contribution per density.
    Neutrality and finite bounds applied in SAME system."""
    E,base,N=map(S.Matrix,(E,base,neutrality));atoms=list(map(S.Matrix,atoms))
    hi,old=map(lambda x:S.Matrix(list(map(q,x))),(upper,initial))
    if not atoms or N.cols!=len(atoms) or hi.rows!=len(atoms) or old.rows!=len(atoms) or any(not 0<=a<=b for a,b in zip(old,hi)) or not zero(N*old):
        raise ValueError('density chart')
    if any(A.shape!=base.shape or h(A).is_positive_semidefinite is not True for A in atoms+[base]):
        raise ValueError('passive material chart')
    f=target_sheet_fibre(T,m,YB,u,E)
    if f['status']!='AFFINE_SHEET_FIBRE':return f
    rhs=f['required_current']-base*E
    def realvec(X):
        a=S.Matrix(list(X));return S.Matrix.vstack(a.applyfunc(S.re),a.applyfunc(S.im))
    M=S.Matrix.vstack(S.Matrix.hstack(*(realvec(A*E) for A in atoms)),N)
    b=S.Matrix.vstack(realvec(rhs),S.zeros(N.rows,1))
    # Existing minimum-cost fibre provides exact range witness and nulls;
    # metric is coordinate norm, not actuator energy.
    proj=minimum_cost_fibre(M,b,S.eye(M.cols))
    if proj['status']!='INHABITED':return dict(status='EMPTY_LINEAR_MATERIAL_FIBRE',residual=proj['residual'])
    K=M.nullspace();K=S.Matrix.hstack(*K) if K else S.zeros(M.cols,0)
    r=bounded_witness(dict(status='AFFINE_POPULATION_FIBRE',matrix=M,rhs=b,
                      particular=proj['control'],kernel=K,upper=hi,initial=old),vertex_budget)
    if r['status']=='CONDITIONAL_DENSITY_WITNESS':
        Y=base+sum((n*A for n,A in zip(r['density'],atoms)),S.zeros(base.rows))
        v=upstream_exact(T,m,Y,YB,u)
        assert zero(v['field']-E)
        r.update(sheet=Y,whole=v)
    return dict(r,physical_admission=False)

def cold_atom(charge,mass,nu,B,omega,thickness,trace,reference=1):
    """RMS exp(+i omega t), arbitrary signed B vector in same frame.
    Tensor per unit species density. Thin-sheet tangential trace supplied;
    ignores vertical electric-field Schur correction (a separate layer model).
    """
    z,m,v,w,d,y=map(q,(charge,mass,nu,omega,thickness,reference));B=S.Matrix(B);L=S.Matrix(trace)
    if z==0 or min(m,v,d,y)<=0 or B.shape!=(3,1) or L.rows!=3 or any(x.is_real is not True for x in list(B)+list(L)):
        raise ValueError('cold tensor chart')
    x,b,c=B;J=S.Matrix([[0,-c,b],[c,0,-x],[-b,x,0]])
    A=(v+S.I*w)*S.eye(3)+z*J/m
    C=d*z*z/(m*y)*L.T*A.inv()*L
    assert h(C).applyfunc(S.simplify).is_positive_semidefinite is True
    return C.applyfunc(S.simplify)

def fixture():
    R=S.Rational;T=S.Matrix([[R(1,3),R(2,3)],[R(2,3),R(1,3)]])
    YB=S.Matrix([[R(1,4)]]);u=S.ones(1,1);base=S.zeros(1)
    atoms=[S.Matrix([[R(1,4)]]),S.Matrix([[R(1,4)]])]
    N=S.Matrix([[-1,1]])
    # known material target, no antenna or useful collector
    y=upstream_exact(T,1,[[R(1,2)]],YB,u)
    E=y['field'];b=outer_target(T,1,YB,u,E,YB,1)
    assert b['inside'] and b['sheet_work']==y['sheet_heat']
    f=material_target(T,1,YB,u,E,base,atoms,N,[2,2],[0,0])
    assert f['density']==S.ones(2,1)
    assert material_target(T,1,YB,u,E,base,atoms,N,[0,0],[0,0])['status']=='EMPTY_BOUNDED_FIBRE'
    assert not outer_target(T,1,YB,u,100*E,YB,1)['inside']
    A=cold_atom(-1,1,1,[0,0,1],0,1,[[1,0],[0,1],[0,0]])
    assert A==S.Matrix([[R(1,2),-R(1,2)],[R(1,2),R(1,2)]])
    # Whole target plus history for a normalized one-cell pair model.
    s=history([0],[0],[2],[1],[1],[dict(transport=[[1]],thermal_transport=[[1]],removed=[0],
        target_pairs=[1],target_heat=[0],cooling=[0],natural=[0],absorbed=[0],deposition_cap=[1])])
    assert s['status']=='CONDITIONAL_HISTORY' and s['controller_deposition']==1
    assert not s['restored']
    print('PASS passive outer, exact joint material target, source replay and history controls',flush=True)
if __name__=='__main__':fixture()

# The scalar ellipsoid is an outer relaxation. Recover the stronger
# operator-level feasibility on all original source columns at once.
def passive_action_certificate(E,J):
    """Exact retrospective test for existence of an abstract accretive
    linear map Y with YE=J, not an atmospheric constitutive realization.
    No restriction of reciprocity, locality, density, causal bandwidth
    or resource limits is paid here. Do not use the formal completion
    as a physical receiving-state witness. Keep the signed residuals.
    """
    E,J=map(S.Matrix,(E,J))
    if E.shape!=J.shape or min(E.shape)<1 or E.has(S.Float) or J.has(S.Float):
        raise ValueError('exact action chart')
    if any(not (S.re(x).is_Rational is True and S.im(x).is_Rational is True)
           for x in list(E)+list(J)):
        raise ValueError('exact rational complex action required')
    simplify=lambda A:A.applyfunc(S.simplify)
    P=simplify(E*E.pinv())
    A=simplify(J*E.pinv())
    mismatch=simplify(J-A*E)
    G=simplify(h(E.H*J))
    if not zero(mismatch):
        return dict(status='EMPTY_LINEAR_ACTION',kernel_residual=mismatch,
                    gram=G,physical_admission=False)
    if G.is_positive_semidefinite is False:
        return dict(status='EMPTY_PASSIVE_ACTION',kernel_residual=mismatch,
                    gram=G,physical_admission=False)
    if G.is_positive_semidefinite is not True:
        return dict(status='PASSIVITY_UNDECIDED',gram=G,physical_admission=False)
    # Block cancellation certificate only: with A=A P,
    # the Hermitian compression of A to im(E) is PSD by congruence.
    # Off-diagonal Hermitian contributions cancel by skew extension.
    # This pays the abstract action test, not any physical material.
    K=simplify(P*h(A)*P)
    assert K.is_positive_semidefinite is True
    assert zero(A-A*P) and zero(P-P.H) and zero(P*P-P)
    assert zero(K-E.pinv().H*G*E.pinv())
    return dict(status='ABSTRACT_PASSIVE_ACTION_EXISTS',gram=G,
                observed_projector=P,hidden_projector=S.eye(E.rows)-P,
                hermitian_compression=K,kernel_residual=mismatch,
                physical_admission=False)

def target_action_audit(T,m,YB,u,E):
    """Reuse the original feedback inverse, then assess the complete
    column action, not just total trace work. A passed audit is an
    outer candidate only; actual material_target + history + terminal
    replay and costs remain necessary for inner physical membership."""
    f=target_sheet_fibre(T,m,YB,u,E)
    if f['status']!='AFFINE_SHEET_FIBRE':return dict(f,physical_admission=False)
    # Matrix-valued completion of the existing scalar ellipsoid.
    # This is one joint source-column constraint, not a collection of
    # independent trace budgets or a selected polarization.
    z=effective_source(T,m,YB,u)
    E=S.Matrix(E);H=z['H'];c=z['centre'];D=E-c
    radius=(c.H*H*c).applyfunc(S.simplify)
    distance=(D.H*H*D).applyfunc(S.simplify)
    a=passive_action_certificate(E,f['required_current'])
    assert zero(a['gram']-radius+distance)
    return dict(a,radius_gram=radius,distance_gram=distance,
                physical_admission=False)

def quadratic_outer_certificate(H,centre,r2,Q,cap,multiplier):
    """Check a supplied exact upper certificate on the existing field
    ellipsoid. For one field column, f=e^H Q e (Hermitian Q);
    H>0, (e-c)^H H(e-c)<=r2. A PSD augmented block certifies
    cap-f-lambda*(r2-(e-c)^H H(e-c)) >=0 for every e.
    No solver, material selection or parameter search. A refusal does
    not exclude a target. Objective may be signed; it is NOT automatically
    useful output. All units and coverage supplied by caller.
    """
    H,c,Q=map(S.Matrix,(H,centre,Q))
    r2,cap,lam=map(q,(r2,cap,multiplier))
    n=H.rows
    if H.shape!=(n,n) or Q.shape!=H.shape or c.shape!=(n,1) or n<1 or H!=H.H or Q!=Q.H or H.is_positive_definite is not True or min(r2,lam)<0:
        raise ValueError('ellipsoid chart')
    if any(M.has(S.Float) for M in (H,c,Q)):
        raise ValueError('exact chart required')
    K=lam*H-Q
    b=-lam*H*c
    z=S.simplify(cap-lam*r2+lam*(c.H*H*c)[0])
    M=K.row_join(b).col_join(b.H.row_join(S.Matrix([[z]]))).applyfunc(S.simplify)
    return dict(status='CERTIFIED_OUTER' if M.is_positive_semidefinite is True else
                'CERTIFICATE_NOT_ADMITTED',upper=cap if M.is_positive_semidefinite is True else None,
                slack=M,physical_admission=False)

def joint_target_fixture():
    R=S.Rational
    E=S.eye(2);J=S.diag(2,-1)
    # Positive trace total, but one column violates passivity.
    assert S.trace(h(E.H*J))==1
    assert passive_action_certificate(E,J)['status']=='EMPTY_PASSIVE_ACTION'
    E=S.Matrix([[1,0],[0,0]])
    assert passive_action_certificate(E,S.eye(2))['status']=='EMPTY_LINEAR_ACTION'
    # Unobserved cross coupling need not vanish; observed Hermitian
    # compression zero can coexist with nonzero skew action.
    J=S.Matrix([[0,0],[2,0]])
    x=passive_action_certificate(E,J)
    assert x['status']=='ABSTRACT_PASSIVE_ACTION_EXISTS'
    assert x['hermitian_compression']==S.zeros(2)
    assert x['hidden_projector']==S.diag(0,1)
    assert passive_action_certificate(S.zeros(2),S.zeros(2))['status']=='ABSTRACT_PASSIVE_ACTION_EXISTS'
    # A complex source retains phase.
    E=S.Matrix([[1],[S.I]]);J=S.I*E
    assert passive_action_certificate(E,J)['status']=='ABSTRACT_PASSIVE_ACTION_EXISTS'
    # Original feedback owner, two coherent source columns. Same
    # target passes the trace ellipsoid but fails the matrix action.
    I=S.eye(2);T=(I/3).row_join(2*I/3).col_join((2*I/3).row_join(I/3))
    f=effective_source(T,2,I/4,I);c=f['centre']
    E=c*S.diag(1,2+R(1,10))
    assert outer_target(T,2,I/4,I,E,I/4,1)['inside']
    assert target_action_audit(T,2,I/4,I,E)['status']=='EMPTY_PASSIVE_ACTION'
    z=target_action_audit(T,2,I/4,I,c)
    assert z['status']=='ABSTRACT_PASSIVE_ACTION_EXISTS'
    assert z['distance_gram']==S.zeros(2)
    H=S.eye(1);c=S.ones(1,1);Q=H
    # |e-1|<=1 -> |e|²<=4, exactly with lambda=2.
    assert quadratic_outer_certificate(H,c,1,Q,4,2)['upper']==4
    assert quadratic_outer_certificate(H,c,1,Q,3,2)['upper'] is None
    # Signed objective can be bounded without pretending it is a load.
    assert quadratic_outer_certificate(H,S.zeros(1,1),1,-Q,0,0)['upper']==0
    print('PASS joint action, trace-negative control and exact outer-certificate fixtures',flush=True)

if __name__=='__main__':joint_target_fixture()

# Retrospective passive material-history producer on the existing
# exact finite model. No physical receiver, actuation or load design.
def passive_history_candidate(chart,observations,material,ports,absorption_duals,
                              terminal_duals,auxiliary_cost,receipts,policy_id,
                              *,field_return_verified=False):
    """One declared held-state finite model, no optimization. Each bin
    uses its START material density; original count/thermal history
    then updates at the end of the bin. Supplied constitutive atoms and
    frame/metric must be valid on that slice; this is not a physical
    quasi-static/causal transient proof. Full field/flight return and
    application validity are independent premises.
    For a lower on an observation fibre the SAME specified absorbed
    energy must be supported throughout that fibre. No independently
    supplied sheet heat is counted as external natural funding.
    """
    from solar_earth_common_source_comparison import exact_port,replay,psd
    from solar_earth_source_history_budget import indexed_form,objective_bracket
    keys=chart['windows'];n=len(material['pairs'])
    if (set(ports)!=set(keys) or set(absorption_duals)!=set(keys) or
        len(material['steps'])!=len(keys) or n<1):
        raise ValueError('material/port history clock')
    if any(not isinstance(receipts.get(k),str) or not receipts[k]
            for k in ('material','response','cost','policy')):
        raise ValueError('material history provenance')
    if type(field_return_verified) is not bool:raise ValueError('explicit field return')
    # No additional external material input or paid controller in this
    # passive-only producer. The original history law derives paid work.
    if any(any(q(x)!=0 for x in step['natural']) for step in material['steps']):
        return dict(status='OTHER_NATURAL_FUNDING_UNJOINED',physical_admission=False)
    hist=history(material['pairs'],material['heat'],material['total'],
                 material['volume'],material['ion_energy'],material['steps'])
    if hist['status']!='CONDITIONAL_HISTORY':
        return dict(status=hist['status'],material=hist,physical_admission=False)
    if hist['controller_input']!=0:
        return dict(status='NOT_PASSIVE_HISTORY',material=hist,physical_admission=False)
    # The existing port replay certifies total sheet work only. A
    # nonzero total does not identify its distribution over material
    # cells. Refuse positive multi-cell deposition until cell-resolved
    # work forms are independently tied to the same field and clock.
    # Zero total permits only zero nonnegative cell absorption.
    if n>1 and any(r['absorbed']!=0 for r in hist['rows']):
        return dict(status='CELL_ABSORPTION_FIBRE_UNPAID',material=hist,
                    physical_admission=False)
    density=S.Matrix([q(x)/q(v) for x,v in zip(material['pairs'],material['volume'])])
    forms={};audit=[]
    for j,(k,m,dt) in enumerate(zip(keys,chart['dimensions'],chart['durations'])):
        row=ports[k]
        base=S.Matrix(row['base']);atoms=list(map(S.Matrix,row['atoms']))
        if len(atoms)!=n or any(A.shape!=base.shape or not psd(h(A)) or A.has(S.Float)
                                for A in atoms+[base]):
            raise ValueError('declared material operator')
        Y=base+sum((x*A for x,A in zip(density,atoms)),S.zeros(base.rows))
        port=exact_port(row['T'],m,Y,row['Ybelow'],row['B'])
        out=replay(port,row['load'])
        # Embed this sheet-loss form on the SAME complete source chart.
        # The dt conversion happens exactly once in indexed_form.
        zero_forms={name:S.zeros(dim) for name,dim in zip(keys,chart['dimensions'])}
        zero_forms[k]=out['sheet_loss']
        D=indexed_form(chart,zero_forms,True,True)
        lo,hi=objective_bracket(D,D,observations,absorption_duals[k],gross=True)
        expected=hist['rows'][j]['absorbed']
        if lo!=expected or hi!=expected:
            return dict(status='ABSORPTION_FIBRE_UNPAID',bin=k,
                        observed_interval=(lo,hi),required=expected,
                        physical_admission=False)
        forms[k]=out['load']
        audit.append(dict(bin=k,density=density,sheet=Y,absorbed_work=expected,
                          terminal_form=out['load'],matching_gap=out['matching_gap']))
        density=hist['rows'][j]['density']
    restored=hist['restored'] and field_return_verified
    if restored and any(not isinstance(receipts.get(k),str) or not receipts[k]
                        for k in ('restoration','admissibility')):
        raise ValueError('return/admissibility provenance')
    # Costs still include any nonnegative passive parasitic/maintenance
    # cost, even with zero material controller input.
    candidate=dict(id=policy_id,chart=chart,forms_lower=forms,forms_upper=forms,
                   cost=auxiliary_cost,duals=terminal_duals,receipts=receipts,
                   **{'return':'verified' if restored else 'unknown'})
    return dict(status='CONDITIONAL_PASSIVE_HISTORY' if restored else
                'CONDITIONAL_HISTORY_RETURN_UNPAID',candidate=candidate,
                material=hist,rows=audit,physical_admission=False)

def passive_history_fixture():
    from solar_earth_source_history_budget import indexed_chart
    from solar_earth_joint_feasibility_gate import certified_candidate,net_row
    R=S.Rational
    ct=dict(source='fixture',boundary='fixture',clock='fixture',resources='fixture',
            unit='normalized work',frame='fixture',basis='fixture',calibration='fixture')
    z=indexed_chart(ct,[dict(id='one',start_s=0,end_s=1,modes=1)])
    # Exact abstract port fixture (not Earth parameters). No sheet heat,
    # no population/thermal change, no controller. Full scalar covariance.
    step=dict(transport=[[1]],thermal_transport=[[1]],removed=[0],target_pairs=[0],
              target_heat=[0],cooling=[0],natural=[0],absorbed=[0],deposition_cap=[0])
    material=dict(pairs=[0],heat=[0],total=[1],volume=[1],ion_energy=[1],steps=[step])
    row=dict(T=[[R(1,3),R(2,3)],[R(2,3),R(1,3)]],Ybelow=[[R(1,4)]],
             B=[[1]],load=[[1]],base=[[0]],atoms=[[[0]]])
    obs=[(S.eye(1),1,1)]
    receipts={k:'fixture:'+k for k in ('material','response','cost','policy','restoration','admissibility')}
    args=(z,obs,material,{'one':row},{'one':{'lower':[0],'upper':[0]}},
          {'upper':[1]},[0,0],receipts,'p')
    x=passive_history_candidate(*args,field_return_verified=True)
    assert x['status']=='CONDITIONAL_PASSIVE_HISTORY'
    D=x['candidate']['forms_lower']['one'][0]
    x['candidate']['duals']={'lower':[D],'upper':[D]}
    assert net_row(certified_candidate(z,x['candidate'],obs)['row'])==(D,D)
    y=passive_history_candidate(*args)
    assert y['status']=='CONDITIONAL_HISTORY_RETURN_UNPAID'
    assert net_row(certified_candidate(z,y['candidate'],obs)['row'])[0] is None
    args2=list(args);args2[4]={'one':{}}
    assert passive_history_candidate(*args2,field_return_verified=True)['status']=='ABSORPTION_FIBRE_UNPAID'
    # Two cells, all dissipative action in the first, but the supplied
    # local ledger falsely assigns it to the zero-action second cell.
    # Matching the total and restoring material stores cannot pay this.
    from solar_earth_common_source_comparison import exact_port,replay
    row2=dict(row,atoms=[[[1]],[[0]]])
    port=exact_port(row2['T'],1,[[1]],row2['Ybelow'],row2['B'])
    a=replay(port,row2['load'])['sheet_loss'][0]
    assert a>0
    step2=dict(transport=[[1,0],[0,1]],thermal_transport=[[1,0],[0,1]],
               removed=[0,0],target_pairs=[1,1],target_heat=[0,0],
               cooling=[0,a],natural=[0,0],absorbed=[0,a],deposition_cap=[0,0])
    mat2=dict(pairs=[1,1],heat=[0,0],total=[1,1],volume=[1,1],
              ion_energy=[1,1],steps=[step2])
    x=passive_history_candidate(z,obs,mat2,{'one':row2},
          {'one':{'lower':[a],'upper':[a]}},{'upper':[1]},[0,0],
          receipts,'p',field_return_verified=True)
    assert x['status']=='CELL_ABSORPTION_FIBRE_UNPAID'
    print('PASS original passive material/port replay, common absorbed-work, cell allocation refusal and return controls',flush=True)

if __name__=='__main__':passive_history_fixture()
