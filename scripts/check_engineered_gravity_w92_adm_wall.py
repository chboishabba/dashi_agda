"""W92: actual ADM multiplier jets and frozen F8 principal boundary inverse.
Exact controls, not native evolution or full variable-coefficient stability.
"""
import argparse, json
from pathlib import Path
import sympy as s


def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(s.simplify)==s.zeros(*x.shape)
    else:
        assert s.simplify(x)==0,x


def adm():
    t=s.symbols('t',real=True); m,mq,eta,f,d=s.symbols('m mq eta f d',positive=True)
    h=s.Matrix([[2,1,0],[1,3,0],[0,0,2]]); ell=s.Matrix([[1,2,0],[2,-1,1],[0,1,2]])
    p=s.Matrix([1,-2,3]); I=h.inv(); P=(p.T*I*p)[0]; P1=-(p.T*I*ell*I*p)[0]
    e=s.sqrt(m*m+P); e1=(m*mq*eta+P1/2)/e; tr=s.trace(I*ell)
    Pnew=(p.T*(h+t*ell).inv()*p)[0]; enew=s.sqrt((m+t*mq*eta)**2+Pnew)
    vol=s.sqrt((h+t*ell).det()/h.det())
    zero(s.diff((f+t*d)*(enew+Pnew/enew)/vol,t).subs(t,0)-(d*(e+P/e)+f*((1-P/e**2)*e1+P1/e-tr*(e+P/e)/2)))
    # Maximal kinematics h_t=-2NK+Lie_beta h: 12 chi_t=2 div beta.
    N,chi=s.symbols('N chi'); K=s.diag(1,-1,0); B=s.Matrix([[1,2,0],[2,3,1],[0,1,4]])
    zero(s.trace(-2*N*K+B+B.T)-2*s.trace(B))
    zero(s.trace(4*chi*s.eye(3))-12*chi)
    # Constraint-annihilator reconstruction, finite exact sign control.
    # Variables (q_free,chi,p_free,p_long) with C=(chi+2q, p_long-3p).
    # Gauge fixing here is schematic, not the Einstein constraint bracket.
    E=s.Matrix([[1,0],[-2,0],[0,1],[0,3]])
    C=s.Matrix([[2,1,0,0],[0,0,-3,1]])
    V=s.Matrix([[0,0],[1,0],[0,0],[0,1]])
    zero(C*E);zero(C*V-s.eye(2))
    x=s.Matrix(s.symbols('x:4')); z=s.Matrix(s.symbols('z:2'))
    lam=-V.T*x; grad=x+C.T*lam
    zero(V.T*grad);zero(E.T*grad-E.T*x)
    R=V*s.Matrix(s.symbols('r:2'));zero(C*R-s.Matrix(s.symbols('r:2')))
    return {'fixed_covector_lapse_source':'exact','maximal_trace_kinematics':'exact','constraint_adjoint_and_residual_control':'exact'}


def wall():
    k,K,w,lam=s.symbols('k K w lam',positive=True); z,u,v=s.symbols('z u v'); I=s.I
    # Literal frozen derivative terms of original material and Israel rows.
    dr=K*z*u+w*I*k*v; dp=K*z*u+w*I*k*v/3
    T=s.diag(-dr,dp,dp,dp);T[0,3]=-w*z*v-K*I*k*u;T[3,0]=-T[0,3]
    eta=s.diag(-1,1,1,1); g=2*eta*(-3*T+s.trace(T)*s.eye(4))
    zero(g-g.T);h=-g/lam;l=h[0,0];j=s.trace(h[1:,1:]);m=h[0,3]
    clock=-z*(l+j)/2+I*k*m
    fluid=z*m+I*k*(-j/6-l/2)
    zero(clock+K*(8*z*z+6*k*k)*u/lam)
    zero(fluid-w*(6*z*z+4*k*k)*v/lam)
    Pc=lam**3+8*K*lam**2-2*K*k*k
    Pf=lam**3-6*w*lam**2-s.Rational(2,3)*k*k*lam+2*w*k*k
    zero(s.expand(lam*((z*z+k*k)*u-clock)).subs(z*z,lam*lam-k*k)-Pc*u)
    zero(s.expand(lam*((z*z+k*k/3)*v-fluid)).subs(z*z,lam*lam-k*k)-Pf*v)
    zero(Pc.subs(lam,k)-k*k*(k+6*K));zero(Pf.subs(lam,k)-k*k*(k-12*w)/3)
    zero(Pf.subs(lam,3*w)+27*w**3)
    zero(s.discriminant(Pf,lam)-4*k*k*(8*k**4+351*k*k*w*w+11664*w**4)/27)
    # Transverse displacement: normal mixed stress derivative alone.
    vt=s.symbols('vt');zero(lam*(z*z*vt-z*(6*w*z*vt/lam))-z*z*(lam-6*w)*vt)
    return {'clock_polynomial':str(Pc),'fluid_polynomial':str(Pf),'transverse_factor':'z^2*(lam-6*w)','fluid_discriminant':'positive for k,w>0','high_frequency_threshold':'k>12*w','scope':'frozen derivative wall half-space only'}


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    out={'adm':adm(),'F8':wall(),'native_evolution':False,'full_adm_graph_certified':False,'variable_coefficient_feedback_closed':False,'physical_admission':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
