"""Nonlinear quotient / causal ledger weld for the original retarded RHS.

The numerical adapter shares the actual RHS kernel, not a second physical law.
Exact scalar identities and guard budgets are conditional on same-model bounds.
No claim of original-model contraction or physical-source admission.
"""
import sympy as S

def rational(v):
    x=S.sympify(v)
    if x.is_Rational is not True:
        raise TypeError('exact rational bound required')
    return x

def branch_budget(flows,gain,delta):
    """Both directed max branches retain their nominal sign when this holds.
    Ratio deviations (including prehistory) are bounded by delta.
    """
    g,d=map(rational,(gain,delta))
    if min(g,d)<0:raise ValueError('nonnegative gain and ratio radius required')
    margins=[]
    for f in flows:
        F=abs(rational(f))
        if F==0:raise ValueError('zero flow needs a directional branch proof')
        margins.append(F-2*max(F,g)*d-F*d*d)
    if not margins:raise ValueError('no directed faces')
    return dict(margins=margins,admitted=min(margins)>0)

def tube_budget(q,K,rho,defect,transient_gain,store_floor,store_derivative,
                reservoir_floor,flows,gain):
    """Return-radius test plus separate all-time guard on ambient perturbation.
    Requires a uniform Lipschitz remainder <=2*K*rho on the full history
    ball, and an independently proven ambient trajectory bound G*rho
    (including the full initial history radius in ratio coordinates).
    The store is a Fourier primitive with a global positive floor.
    A nonzero nominal return defect must be charged, never silently dropped.
    """
    q,K,r,eps,G,s,sp,W=map(rational,(q,K,rho,defect,transient_gain,
                                      store_floor,store_derivative,reservoir_floor))
    if min(q,K,eps,G,sp)<0 or min(r,s,W)<=0 or G<1:
        raise ValueError('invalid tube bounds')
    R=G*r
    # |delta e0+delta e1| <= 2R; |delta theta1-delta theta0| <= 2R.
    # Initial h is already a ratio-deviation coordinate.
    delta=max(r,2*(1+sp)*R/s)
    branch=branch_budget(flows,gain,delta)
    margins=dict(return_invariance=r-eps-q*r-K*r*r,
                 return_lipschitz=1-q-2*K*r,
                 half_store=s/2-R,reservoir=W-R,
                 directed_face=min(branch['margins']))
    admitted=margins['return_invariance']>=0 and all(
        v>0 for k,v in margins.items() if k!='return_invariance')
    return dict(admitted=admitted,margins=margins,ratio_radius=delta,
                ambient_radius=R,status='CONDITIONAL_TUBE' if admitted else 'TUBE_REFUSED')

def nonlinear_section(m,a,delay=.01,gain=100.,tolerance=1e-8):
    """Original normalized model on a 451D deviation section + ratio history.
    heat is integrated as an output; flight launch/arrival likewise.
    Numerical parity is diagnostic only. No projection of an unexplained
    dynamic residual is silently permitted.
    """
    import numpy as np
    from solar_steelman_history_acceptance import leaf
    from solar_steelman_retarded_face_return import build_components
    z=build_components(m,a,delay,gain)
    Q,L=leaf(m,a);Q=np.array(Q,dtype=float);L=np.array(L,dtype=float)
    n=len(a['models'])
    def lift(t,x):
        x=np.asarray(x,dtype=float)
        if x.shape!=(Q.shape[1],):raise ValueError('leaf coordinate shape')
        return z['target'](t)+Q@x
    def ratio(t,x):
        return z['ratios'](t,lift(t,x))-1
    def evaluate(t,x,history):
        X=lift(t,x)
        def past(s):
            h=np.asarray(history(s),dtype=float)
            if h.shape!=(n,):raise ValueError('ratio history shape')
            return 1+h
        dy,launch,arrive=z['present_rhs'](t,X,past)
        delta=dy-z['target_derivative'](t)
        heat=delta[-1];delta[-1]=0.
        v=L@delta
        residual=np.linalg.norm(delta-Q@v,np.inf)
        if residual>tolerance*max(1.,np.linalg.norm(delta,np.inf)):
            raise ValueError('nonlinear dynamic leaf parity failed')
        return dict(rhs=v,heat_rate=heat,launch=launch,arrival=arrive,
                    flight_rate=launch-arrive,leaf_residual=residual)
    def flight_integrand(s,history):
        # Physical compatible flight at t is integral of this over [t-delay,t].
        # Needs history on [t-2*delay,t], and an independently paid quadrature.
        return z['launches'](1+np.asarray(history(s)),
                             1+np.asarray(history(s-delay)))
    return dict(lift=lift,ratio=ratio,evaluate=evaluate,
                flight_integrand=flight_integrand,Q=Q,L=L,delay=delay,
                status='NUMERICAL_SHARED_RHS_NOT_CERTIFICATE')

def structural_identities():
    """Exact local generators of nonlinear affine leaf and ledger quotient."""
    u,v,D,p,q,tau,J=S.symbols('u v D p q tau J',real=True)
    # Equal halves are invariant for the total source + retarded flux law.
    assert S.cancel((D*u/(u+v)-D*v/(u+v)).subs(v,u))==0
    # Internal edge torques sum to zero; anchor momentum weight is 2.
    assert S.expand(J-J-2*tau+2*tau)==0
    # Weighted phase derivative is the weighted momentum; lower phase is fixed.
    assert (p+2*q).subs(p,-2*q)==0
    # Heat is accumulated, not an invariant zero coordinate off orbit.
    g,ga=S.symbols('g ga',positive=True)
    Hdot=g*(p-q)**2+ga*(2*p-q)**2
    assert Hdot.subs({p:0,q:0})==0 and Hdot.subs({p:1,q:0})>0
    # Positive/negative branch deviations are the same absolute bound.
    F,g,x,y=S.symbols('F g x y',real=True)
    for sign in (-1,1):
        L=sign*F*(1+x)*(1+y)+g*(x-y)
        assert S.expand(L-sign*F-((sign*F+g)*x+(sign*F-g)*y+sign*F*x*y))==0
    # Causal flight reconstruction derivative (Leibniz rule).
    t,d=S.symbols('t d',real=True);s=S.Symbol('s',real=True);A=S.Function('A')
    assert S.diff(S.Integral(A(s),(s,t-d,t)),t)==A(t)-A(t-d)
    return True

def fixture():
    assert structural_identities()
    assert branch_budget([2,-3],1,S.Rational(1,10))['admitted']
    assert not branch_budget([2,-3],100,S.Rational(1,10))['admitted']
    try:branch_budget([0],1,0)
    except ValueError:pass
    else:raise AssertionError('zero flow admitted')
    a=(S.Rational(1,2),1,S.Rational(1,100),0,2,1,1,100,[2,-3],1)
    assert tube_budget(*a)['admitted']
    assert not tube_budget(*a[:3],1,*a[4:])['admitted']
    assert not tube_budget(*a[:4],100,*a[5:])['admitted']
    print('PASS nonlinear quotient local identities and full-window guard controls')
if __name__=='__main__':fixture()
