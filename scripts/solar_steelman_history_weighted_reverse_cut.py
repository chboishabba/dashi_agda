"""Weld-first exact weighted history certificate: algebraic tests, reverse whole
period, nonlinear tube. Sufficient-only: no source/physical admission.
Original 599D model still requires signed weighted certificates.
"""
import sympy as S
from solar_steelman_history_residual import rational, exp_upper

def q(x): return S.Rational(rational(x))

def psd(M,strict=False):
    """Fraction-free-input rational symmetric Schur pivots; zero pivots checked."""
    M=S.Matrix(M)
    if M.rows!=M.cols or M!=M.T or any(not x.is_Rational for x in M):
        raise TypeError('exact rational symmetric matrix required')
    if strict and M.rows==0:return False
    A=M.copy()
    for i in range(A.rows):
        v=A[i,i]
        if v<0 or strict and v==0:return False
        if v==0:
            if any(A[i,j]!=0 for j in range(i+1,A.rows)):return False
            continue
        for j in range(i+1,A.rows):
            for k in range(j,A.rows):
                A[j,k]=A[k,j]=A[j,k]-A[j,i]*A[i,k]/v
            A[j,i]=A[i,j]=S.S.Zero
    return True

def weighted_inequalities(P,H,A,B,C,R,mu,b,c,r):
    """Required P,Q metrics and uniform upper coefficients in exact Q."""
    P,H,A,B,C,R=map(S.Matrix,(P,H,A,B,C,R))
    mu,b,c,r=map(q,(mu,b,c,r))
    if not psd(P,True) or not psd(H,True):raise ValueError('metrics not SPD')
    if A.shape!=P.shape or B.shape!=(P.rows,H.rows) or C.shape!=(P.rows,H.rows) or R.shape!=(H.rows,P.rows):
        raise ValueError('operator shapes')
    if min(b,c,r)<0:raise ValueError('nonnegative norms required')
    return {
        'present':2*mu*P-(P*A+A.T*P),
        'delay1':b*b*H-B.T*P*B,
        'delay2':c*c*H-C.T*P*C,
        'ratio':r*r*P-R.T*H*R}

def witness(P,H,A,B,C,R,mu,b,c,r):
    return {k:psd(v) for k,v in weighted_inequalities(P,H,A,B,C,R,mu,b,c,r).items()}

def bernstein_controls(M,s):
    M=S.Matrix(M)
    if M.rows!=M.cols or M!=M.T:raise ValueError('symmetric polynomial needed')
    polys=[S.Poly(v,s,domain=S.QQ) for v in M]
    degree=max((p.degree() for p in polys if not p.is_zero),default=0)
    return [S.Matrix(M.rows,M.cols,lambda i,j:
      sum(polys[i*M.cols+j].nth(k)*S.binomial(t,k)/S.binomial(degree,k)
          for k in range(t+1))) for t in range(degree+1)]

def polynomial_witness(P,H,A,B,C,R,mu,b,c,r,s):
    """PSD at EVERY Bernstein control matrix proves slab-wide inequalities."""
    matrices=weighted_inequalities(P,H,A,B,C,R,mu,b,c,r)
    out={}
    for name,v in matrices.items():
        blocks=bernstein_controls(v,s)
        out[name]=dict(admitted=all(psd(G) for G in blocks),controls=len(blocks))
    return out

def norm_error_transfer(P,H,alpha_H,beta_P,error):
    """Convert a certified rectangular ||E||infty to weighted ||E||H->P.
    P <= beta_P I and H >= alpha_H I are verified, not asserted.
    ||E||weighted <= sqrt(beta_P * rows / alpha_H) ||E||infty.
    """
    P,H=map(S.Matrix,(P,H));alpha_H,beta_P,error=map(q,(alpha_H,beta_P,error))
    if min(alpha_H,beta_P)<=0 or error<0:raise ValueError('positive metric bounds')
    if not psd(H-alpha_H*S.eye(H.rows)) or not psd(beta_P*S.eye(P.rows)-P):
        raise ValueError('unpaid metric comparison')
    factor=S.ceiling(S.sqrt(beta_P*P.rows/alpha_H))
    return factor*error

def lossless_core_obstructs_diagonal_damping(Pcore,Acore):
    """Exact no-go: diag(Pcore,Ptail) cannot have strictly negative
    instantaneous log norm when Pcore Acore+Acore.T Pcore=0.
    Finite-window observability or cross-terms may still give decay.
    """
    Pcore,Acore=map(S.Matrix,(Pcore,Acore))
    if not psd(Pcore,True) or Acore.shape!=Pcore.shape:raise ValueError('invalid core')
    if Pcore*Acore+Acore.T*Pcore!=S.zeros(Pcore.rows):raise ValueError('core not skew')
    return True

def decay_upper(x,steps=8):
    """exp(-x) <= (1+x/2**steps)**(-2**steps), exact rationals."""
    x=rational(x)
    if x<0:raise ValueError('negative decay')
    n=2**steps
    return q((1+x/n)**(-n))

def reverse_whole_period(mu,b,c,r,tau,T,eta):
    """Weighted Halanay sufficient gate, initial continuous history allowed.
    e^(eta s) history comparison handles both delayed channels.
    Returns strict T-map bound ONLY if signed metric premises are witnessed.
    """
    mu,b,c,r,tau,T,eta=map(q,(mu,b,c,r,tau,T,eta))
    if not (tau>0 and T>2*tau and eta>0 and r>0 and min(b,c)>=0):
        raise ValueError('invalid delay/period/ratio')
    e1=q(exp_upper(eta*tau));e2=q(exp_upper(2*eta*tau))
    margin=-(mu+eta+r*(b*e1+c*e2))
    norm=max(1,r)*max(1,1/r)*decay_upper(eta*(T-2*tau))
    return dict(margin=margin,return_bound=norm,required_mu_below=-(eta+r*(b*e1+c*e2)),
                admitted=bool(margin>0 and norm<1),
                status='CONDITIONAL_STRICT_RETURN' if margin>0 and norm<1 else 'REFUSED_SUFFICIENT_GATE')

def nonlinear_tube(linear_norm,remainder_constant,store_floor,store_coordinate,rho):
    """Exact sufficient F=Lx+N(x) invariant contraction with stores positive.
    Requires separately paid ||N||<=K||x||^2 and Lip(N)<=2*K*rho.
    """
    a,k,s,c,r=map(q,(linear_norm,remainder_constant,store_floor,store_coordinate,rho))
    if min(a,k,s,c,r)<0 or s<=0 or r<=0:raise ValueError('invalid tube')
    inv=a*r+k*r*r<=r;cont=a+2*k*r<1;store=c*r<s
    return dict(invariant=bool(inv),contraction=bool(cont),stores_positive=bool(store),
                admitted=bool(inv and cont and store),remaining_margin=1-a-2*k*r)

def fixture():
    assert psd(S.Matrix([[1,1],[1,1]])) and psd(S.zeros(2))
    assert not psd(S.Matrix([[0,1],[1,0]])) and not psd(S.Matrix([[-1]]))
    assert psd(S.Matrix([[S.Rational(1,10)**40]]),True)
    assert lossless_core_obstructs_diagonal_damping(S.eye(2),S.Matrix([[0,1],[-1,0]]))
    P=S.eye(1);H=S.eye(1);A=S.Matrix([[-2]]);B=S.Matrix([[S.Rational(1,2)]])
    assert all(witness(P,H,A,B,S.zeros(1),S.eye(1),-2,S.Rational(1,2),0,1).values())
    assert not witness(P,H,A,B,S.zeros(1),S.eye(1),-3,S.Rational(1,2),0,1)['present']
    s=S.Symbol('s',real=True)
    z=polynomial_witness(P,H,S.Matrix([[-2-s]]),B,S.zeros(1),S.eye(1),-2,S.Rational(1,2),0,1,s)
    assert all(x['admitted'] for x in z.values())
    assert norm_error_transfer(S.eye(2),S.eye(1),1,1,S.Rational(1,100))==S.Rational(1,50)
    try:norm_error_transfer(S.eye(2),S.eye(1),2,1,S.Rational(1,100))
    except ValueError:pass
    else:raise AssertionError('unpaid weighted comparison admitted')
    assert reverse_whole_period(-4,1,0,1,S.Rational(1,10),10,S.Rational(1,2))['admitted']
    assert not reverse_whole_period(0,1,1,1,S.Rational(1,10),10,S.Rational(1,2))['admitted']
    assert nonlinear_tube(S.Rational(1,2),1,1,1,S.Rational(1,10))['admitted']
    assert not nonlinear_tube(S.Rational(1,2),1,S.Rational(1,100),1,S.Rational(1,10))['admitted']
    print('PASS exact weighted matrix/polynomial gate, no-go, full-return reverse, nonlinear tube/refusal')
if __name__=='__main__':fixture()
