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
