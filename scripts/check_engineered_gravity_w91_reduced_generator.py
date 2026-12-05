"""W91: canonical reduction, translation regularization and F8 material variables.
Exact algebra controls; not a numerical continuum evolution.
"""
import argparse, json
from pathlib import Path
import sympy as s


def zero(x):
    if isinstance(x,s.MatrixBase):
        assert x.applyfunc(s.simplify)==s.zeros(*x.shape)
    else:
        assert s.simplify(x)==0,x


def symplectic():
    # Tracefree momentum annihilates the conformal metric coordinate.
    h=s.Matrix([[2,1,0],[1,3,0],[0,0,2]])
    P=s.Matrix([[1,2,1],[2,0,0],[1,0,-3]])
    P=P-s.trace(P*h)*h.inv()/3
    c1,c2=s.symbols('c1 c2');zero(s.trace(P*h))
    zero(s.trace(P*(4*c1*h)))
    # Orthogonal York analogue: longitudinal momentum annihilates TT variations.
    B=s.Matrix([[1,0,0],[0,1,0],[1,1,0],[0,1,1],[0,0,1]])
    Pi=s.eye(5)-B*(B.T*B).inv()*B.T
    zero(Pi*B);zero(Pi.T-Pi);zero(Pi*Pi-Pi)
    u=s.Matrix(s.symbols('u:5'));v=s.Matrix(s.symbols('v:5'));a=s.Matrix(s.symbols('a:3'))
    zero(((Pi*u+B*a).T*Pi*v-u.T*Pi*v)[0])
    # The momentum-dependent longitudinal constraint does not alter the
    # reduced symplectic pairing if its adjoint annihilator is retained.
    return 6


def translation():
    # A free centre and one coupled oscillator. The centre's conjugate
    # momentum is intentionally retained; translations have zero energy.
    J=s.diag(s.Matrix([[0,1],[-1,0]]),s.Matrix([[0,1],[-1,0]]))
    L=s.Matrix([[0,0,0,0],[0,2,1,0],[0,1,3,0],[0,0,0,4]])
    R=s.diag(1,0,0,0);M=L+R;A=J*L;Ap=J*M;t=s.eye(4)[:,0]
    assert all(M[:i,:i].det()>0 for i in range(1,5))
    zero(L*t);zero(A*t);zero(Ap-A-J*R)
    zero(A.T*L+L*A);zero(Ap.T*M+M*Ap)
    assert A[0,1]!=0 # deleting centre momentum would remove actual motion
    # Exact quotient by centre, not by centre plus momentum.
    B=A[1:,1:];H=L[1:,1:];zero(B.T*H+H*B)
    dt=s.Rational(1,9);C=(s.eye(3)-dt*B).inv()*(s.eye(3)+dt*B)
    zero(C.T*H*C-H)
    return {'regularized_positive':True,'actual_energy_conserved':True,'centre_drift_retained':True,'quotient_dimension':3}


def f8():
    # Literal clock/fluid rows of original_retarded_all_sector.py, one Fourier
    # direction with arbitrary 3-component shift and material displacement.
    t=s.symbols('t',positive=True); k=s.symbols('k',real=True);b=1/t
    K=s.Function('K')(t);w=s.Function('w')(t);l=s.Function('l')(t);j=s.Function('j')(t)
    u=s.Function('u')(t);v=s.Matrix([s.Function('v'+str(i))(t) for i in range(3)])
    m=s.Matrix([s.Function('m'+str(i))(t) for i in range(3)])
    q=s.Matrix([0,0,k/t]);F=s.Matrix(s.symbols('F:4'));dot=lambda a:s.diff(a,t)
    C4=-(dot(l)+dot(j))/2+s.I*(q.T*m)[0]
    utt=-(3*b+dot(K)/K)*dot(u)-((q.T*q)[0]+3*b*b)*u+C4-(3*b+dot(K)/(2*K))*l+F[0]/K
    vtt=dot(m)+b*dot(v)-b*b*v+s.I*q*(s.I*(q.T*v)[0]/3-j/6-l/2)+F[1:4,0]/w
    U=dot(u)+(l+j)/2;V=dot(v)-m
    Up=-(3*b+dot(K)/K)*(U-(l+j)/2)-((q.T*q)[0]+3*b*b)*u+s.I*(q.T*m)[0]-(3*b+dot(K)/(2*K))*l+F[0]/K
    Vp=b*(V+m)-b*b*v+s.I*q*(s.I*(q.T*v)[0]/3-j/6-l/2)+F[1:4,0]/w
    zero(utt+(dot(l)+dot(j))/2-Up);zero(vtt-dot(m)-Vp)
    dr=w*(s.I*(q.T*v)[0]-j/2)+K*(dot(u)+l/2)-3*b*K*u
    dp=w*(s.I*(q.T*v)[0]-j/2)/3+K*(dot(u)+l/2)+(dot(K)+3*b*K)*u
    zero(dr-(w*(s.I*(q.T*v)[0]-j/2)+K*(U-j/2)-3*b*K*u))
    zero(dp-(w*(s.I*(q.T*v)[0]-j/2)/3+K*(U-j/2)+(dot(K)+3*b*K)*u))
    zero(w*(m-dot(v)+b*v)-K*s.I*q*u-(w*(-V+b*v)-K*s.I*q*u))
    zero(w*(dot(v)-b*v)+K*(m+s.I*q*u)-(w*(V+m-b*v)+K*(m+s.I*q*u)))
    # Tangential wall trace cannot be bounded uniformly by bulk energy alone.
    # p(n)=exp(-k n), k>0, half-line: integral (|p_n|^2+k²|p|²)=k.
    n,kk=s.symbols('n kk',positive=True);p=s.exp(-kk*n)
    zero(s.integrate(s.diff(p,n)**2+kk**2*p**2,(n,0,s.oo))-kk)
    assert s.limit(kk**2/kk,kk,s.oo)==s.oo
    return {'adapted_clock_fluid_rows':'exact','all_stress_rows':'exact','tangential_trace_loss_control':'exact','coupled_feedback_closed':False}


def main():
    p=argparse.ArgumentParser();p.add_argument('--receipt',type=Path,required=True);a=p.parse_args()
    out={'symplectic_checks':symplectic(),'translation':translation(),'F8':f8(),'native_evolution':False,'physical_admission':False}
    data=json.dumps(out,indent=2)+'\n';a.receipt.write_text(data);print(data,end='')
if __name__=='__main__':main()
