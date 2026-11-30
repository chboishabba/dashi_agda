"""Multi-period nonlinear history chart and reverse radius comparison.
Reuses method-of-steps replay; exact conditional bounds, no original
certificate or empirical admission. All inputs are same-horizon quantities.
"""
from fractions import Fraction as Q
from solar_steelman_history_residual import rational
from solar_steelman_history_defect_replay import replay

def chart_history(history,nonlinear_endpoint,linear_endpoint):
    """Constant endpoint correction on the entire history; inverse subtracts it.
    Both endpoint values refer to the same state and phase. Works on vectors.
    """
    return lambda s:history(s)+(nonlinear_endpoint-linear_endpoint)

def chart_inverse(history,nonlinear_endpoint,linear_endpoint):
    return chart_history(history,linear_endpoint,nonlinear_endpoint)

def gains(slabs,delay,T,r,initial_scale=1,forcing_scale=1,output_scale=1):
    """Ambient linear response gains to initial state/history and uniform forcing.
    Slabs have (lo,hi,mu,a,b,c) from authenticated local_growth, already
    extended to the SAME multi-period horizon (including exact clock coverage).
    r bounds the nominal ratio readback; delay inputs are initial ratio histories.
    """
    delay,T,r,initial_scale,forcing_scale,output_scale=map(rational,(delay,T,r,initial_scale,forcing_scale,output_scale))
    if min(initial_scale,forcing_scale,output_scale)<1:raise ValueError('invalid norm transfers')
    if r<0:raise ValueError('negative readback')
    rows=[]
    for lo,hi,mu,a,b,c in slabs:
        lo,hi,mu,a,b,c=map(rational,(lo,hi,mu,a,b,c))
        if min(a,b,c)<0:raise ValueError('negative bound')
        rows.append((lo,hi,mu,b*max(1,r),c*max(1,r)))
    if not rows:raise ValueError('empty partition')
    def response(initial,history,forcing):
        obj=replay(delay,T,[(*v,forcing,0) for v in rows],initial,history)
        return max([Q(initial),*map(Q,history)]+[v[3] for v in obj['slabs']])
    return dict(linear=output_scale*response(initial_scale,(1,1),0),
                initial_history=output_scale*response(0,(1,1),0),
                forcing=output_scale*response(0,(0,0),forcing_scale),r=r,horizon=T,delay=delay)

def budget(q,rho,G0,I,D,r0,r,Hratio,Hrhs,bc):
    """Sufficient chart contraction on a radius rho ball, at an exact locked orbit.
    G0,I,D are full-horizon ambient linear, history-only and forcing gains.
    r0 bounds nominal ratio Jacobian; r bounds ratio Lipschitz on the tube.
    Hratio bounds ratio Hessian and Hrhs the present RHS Hessian on the
    mixed (current ambient, two independent past-ratio) max norm.
    bc bounds ||B1||+||B2||. All Hessian/gain witnesses are independent inputs.
    The chart adds nonlinear-minus-linear endpoint to all initial history,
    and removes the corresponding endpoint correction at the return.
    """
    q,rho,G0,I,D,r0,r,Hratio,Hrhs,bc=map(rational,
        (q,rho,G0,I,D,r0,r,Hratio,Hrhs,bc))
    if not 0<=q<1 or rho<=0 or min(G0,I,D,r0,r,Hratio,Hrhs,bc)<0 or G0<1 or r<r0:
        raise ValueError('invalid conditional bounds')
    # Initial history chart correction has Lipschitz constant Hratio*rho.
    base=max(1+Hratio*rho,G0+I*Hratio*rho)
    G=2*base;R=G*rho
    # For t>=0 ratio differences <= r times ambient differences. For
    # prehistory, include the actual initial chart history in the same sup.
    # Residual of delay readback is zero on the prescribed prehistory.
    H=Hrhs*max(1,r)**2+bc*Hratio
    small=D*H*R
    # If small<1/2, continuation and pairwise difference bootstrap hold.
    # Difference between nonlinear and linear chart trajectories:
    error=I*Hratio*rho+D*H*R*G
    # Output ratio residual and inverse chart endpoint correction are both
    # charged. This includes arbitrary continuous history, not just knots.
    lip=max(1,r0)*error+2*Hratio*R*G
    return dict(admitted=small<Q(1,2) and q+lip<1,
                ambient_gain=G,ambient_radius=R,bootstrap_margin=Q(1,2)-small,
                remainder_lipschitz=lip,return_lipschitz=q+lip,
                return_margin=1-q-lip,
                status='CONDITIONAL_MULTIPERIOD_TUBE_BUDGET')

def fixture():
    h=lambda s:2+s
    h2=chart_history(h,Q(3),Q(2));assert h2(0)==3
    assert chart_inverse(h2,Q(3),Q(2))(-1)==h(-1)
    g=gains([(i,i+1,-1,1,0,0) for i in range(4)],1,4,1)
    assert g['linear']==1 and g['forcing']>=1
    a=budget(Q(1,2),Q(1,1000),1,1,1,1,2,1,1,1)
    assert a['admitted']
    assert not budget(Q(1,2),Q(1,10),1,1,1,1,2,1,1,1)['admitted']
    assert not budget(Q(99,100),Q(1,1000),1,1,1,1,2,1,1,1)['admitted']
    print('PASS history chart inverse, same-horizon replay and reverse radius controls')
if __name__=='__main__':fixture()
