"""W90 exact canonical/mechanical and weighted generator controls.
Finite algebra is a regression, not an executed continuum or native history.
"""
import argparse,json
from fractions import Fraction as F
from pathlib import Path
import sympy as s


def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(s.simplify)==s.zeros(*x.shape)
    else:
        assert s.simplify(x)==0,x


def canonical():
    t,x,p=s.symbols('t x p',real=True)
    H=s.Function('H')(x,p); a=s.Function('a')(t,x); phi=s.Function('phi')(t,x)
    d=s.Function('d')(t,x,p); C,Q=s.symbols('C Q',positive=True)
    v=s.diff(H,p); D=lambda u:s.diff(u,x)*v-s.diff(u,p)*s.diff(H,x)
    h1=Q*(phi-v*a); w=d-C*Q*v*a; E=-s.diff(a,t)-s.diff(phi,x)
    zero(s.diff(w,t)+D(w)-C*Q*v*E-(s.diff(d,t)+D(d)+C*D(h1)))
    # Canonical gauge changes A->A+d lambda, phi->phi-lambda_t.
    lam=s.Function('lam')(t,x)
    zero((w.subs(d,d+C*Q*v*s.diff(lam,x)).subs(a,a+s.diff(lam,x)))-w)
    zero((E.subs({a:a+s.diff(lam,x),phi:phi-s.diff(lam,t)},simultaneous=True))-E)
    # Actual weighted energy exchange: C Q v E paired with w/C cancels -j E.
    zero(w/C*(C*Q*v*E)-E*Q*v*w)
    # Isotropic momentum average: integrate angular trace v_x^2 = v^2/3.
    th=s.symbols('th',real=True)
    zero(s.integrate(s.cos(th)**2*s.sin(th),(th,0,s.pi))/2-s.Rational(1,3))
    return 5


def coefficient():
    # W69 inherited bounds, W41 b(q), f=.1, W54 g^2=2 w/f<20.
    # |q|<=.004 and sqrt(2/3)<1; exp(-.004)>=1-.004,
    # exp(.004)<=1/(1-.004). These imply uniform Z=b^3 bounds.
    blo=1-10*F('.004'); bhi=1+10*(1/(1-F('.004'))-1)
    assert blo**3>F('.8') and bhi**3<F('1.14')
    # Orthogonal velocity moment uses C_total, sum of both species, not twice it.
    # N^3/Z * Q^2 * int C p^2/e^2 dp / 3 (isotropic).
    Cvol=4*F(22,7)*26*F('.224')**3/3
    k2=F('1.001')**3*20*F('.05')*Cvol/(3*F('.8'))
    assert k2<F('.75')**2
    return {'Z_lower':'4/5','Z_upper':'57/50','coupling_norm_squared_upper':str(k2),'coupling_norm_upper':'3/4'}


def discrete():
    # Periodic 3-site exact algebraic control of the differential identities.
    # +/- x velocity populations, nonuniform positive field weights. No claim
    # to approximate W69 characteristics or solve its actual PDE.
    I=s.eye(3); O=s.zeros(3); K=s.Matrix([[0,1,-1],[-1,0,1],[1,-1,0]])
    curl=s.BlockMatrix([[O,O,O],[O,O,-K],[O,K,O]]).as_explicit()
    div=K.row_join(O).row_join(O)
    zero(curl-curl.T);zero(div*curl)
    T=s.diag(K,-K); R=I.row_join(I); J=I.row_join(-I).col_join(s.zeros(6,6))
    zero(R*T-div*J);zero(R*J.T)
    Md=s.diag(*range(1,10)); Mb=s.diag(*range(2,11))
    # w'=-T w+J^T Md D, D'=curl Mb B-Jw, B'=-curl Md D.
    A=s.BlockMatrix([[-T,J.T*Md,s.zeros(6,9)],[-J,s.zeros(9),curl*Mb],[s.zeros(9,6),-curl*Md,s.zeros(9)]]).as_explicit()
    M=s.diag(s.eye(6),Md,Mb)
    G=s.BlockMatrix([[-R,div,s.zeros(3,9)],[s.zeros(3,6),s.zeros(3,9),div]]).as_explicit()
    zero(A.T*M+M*A);zero(G*A)
    # Two-sided resolvent and energy-preserving Cayley step, exact rational.
    step=s.Rational(1,11); P=(s.eye(24)-step*A).inv()*(s.eye(24)+step*A)
    zero(P.T*M*P-M);zero(G*P-G)
    assert (s.eye(24)-step*A).det()!=0 and (s.eye(24)+step*A).det()!=0
    bad=s.Matrix(A);bad[6,0]+=1
    assert G*bad!=s.zeros(6,24) and bad.T*M+M*bad!=s.zeros(24)
    return {'dimension':24,'reciprocal_skew':'exact','gauss_and_magnetic_divergence':'exact','two_sided_resolvent':'exact','cayley_energy_and_constraints':'exact','unpaired_current_negative_control':'rejected'}



def f8_lift():
    # W20 actual 15-component principal wave; scalar algebra multiplies I_15.
    p,R,L,g,chi,N,a,k=s.symbols('p R L g chi N a k',real=True)
    wgt=1+2*k*k/a**2; v=(R+L)/2-chi*g
    principal=wgt*p*N*v-(R+L)*N*k*k*p/a**2
    zero(principal-N*p*(R+L)/2+N*chi*g*wgt*p)
    # Orthogonal reflection, four mixed Dirichlet and eleven Neumann rows.
    S=s.diag(*([-1]*4+[1]*11));zero(S.T*S-s.eye(15))
    v0=s.Matrix(s.symbols('r:15'));ell=S*v0
    zero((v0.T*v0-ell.T*ell)[0])
    # True g-dependent flux differs from lifted homogeneous flux.
    zero(N*(R**2-(R-2*g)**2)/4-N*(R-g)*g)
    return {'principal_cancellation':'exact','mixed_reflection':'isometric','true_boundary_work_retained':'exact','feedback_closure':False}


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    out={'canonical_checks':canonical(),'inherited_coefficient_bound':coefficient(),'finite_algebra_control':discrete(),'F8_prescribed_boundary_lift':f8_lift(),'actual_native_evolution':False,'continuum_kernel_verified':False,'physical_admission':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
