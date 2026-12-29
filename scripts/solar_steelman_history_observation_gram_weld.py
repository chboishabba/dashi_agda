"""Rigorous finite-window ODE observability from rational polynomial solution
and exact residual, robust to bounded coefficient errors WITHOUT assuming
44th-derivative closeness. Not yet the retarded-history observation theorem.
"""
import sympy as S
from solar_steelman_history_polynomial_defect import bernstein_bound
from solar_steelman_history_residual import exp_upper
from solar_steelman_history_weighted_reverse_cut import psd

def certificate(A,U,C,s,h,coefficient_error,gram_floor):
    A,U,C=map(S.Matrix,(A,U,C))
    h,delta,alpha=map(S.Rational,(h,coefficient_error,gram_floor))
    n=A.rows;m=C.rows
    if A.shape!=(n,n) or U.shape!=(n,n) or C.cols!=n or min(h,alpha)<=0 or delta<0:
        raise ValueError('incompatible positive interval data')
    if U.subs(s,0)!=S.eye(n):raise ValueError('fundamental approximant must start at identity')
    if any(x.has(S.Float) for X in (A,U,C) for x in X):
        raise TypeError('exact rational-polynomial coefficients required')
    norm=lambda X:bernstein_bound(X,s)
    rho=norm(U.diff(s)-h*A*U)
    A_norm=norm(A);U_norm=norm(U)
    eps=S.Rational(exp_upper(h*(A_norm+delta)))*(rho+h*delta*U_norm)
    Y=C*U;y=norm(Y);c=norm(C);output_error=c*eps
    G=S.Matrix(n,n,lambda i,j:
        S.integrate(S.expand((Y[:,i].T*Y[:,j])[0]),(s,0,1)))
    if G!=G.T:raise AssertionError('non-symmetric Gram')
    perturb=n*m*(2*y*output_error+output_error**2)
    lower_ok=psd(G-alpha*S.eye(n))
    admitted=bool(lower_ok and perturb<alpha)
    return dict(gram=G,gram_floor=alpha,centre_floor_verified=lower_ok,
                coefficient_error=delta,residual=rho,
                fundamental_error=eps,output_error=output_error,
                gram_perturbation=perturb,remaining_margin=alpha-perturb,
                robust_observability=admitted,
                status='CONDITIONAL_FIXED_CLOCK_GRAM_ADMITTED' if admitted
                       else 'QUANTITATIVE_GRAM_GATE_NOT_MET')

def fixture():
    s=S.Symbol('s',real=True)
    A=S.Matrix([[0,1],[0,0]]);U=S.eye(2)+s*A;C=S.Matrix([[1,0]])
    z=certificate(A,U,C,s,1,0,S.Rational(1,25))
    assert z['robust_observability'] and z['residual']==0
    assert z['gram']==S.Matrix([[1,S.Rational(1,2)],[S.Rational(1,2),S.Rational(1,3)]])
    assert certificate(A,U,C,s,1,S.Rational(1,10000),S.Rational(1,25))['robust_observability']
    assert not certificate(A,U,C,s,1,1,S.Rational(1,25))['robust_observability']
    print('PASS exact finite-window observation Gram, outward coefficient error and refusal')
if __name__=='__main__':fixture()
