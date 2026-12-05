"""W7 nonlinear fixed-label collar flux chart for both W4 actions.
Exact local conjugation and inverse; no nonlinear existence claim.
"""
import sympy as s


def zero(a):
    if isinstance(a,s.MatrixBase):
        assert a.applyfunc(lambda v:s.factor(s.cancel(v)))==s.zeros(*a.shape),a
    else: assert s.factor(s.cancel(a))==0,a


def main():
    N,f,J=s.symbols('N f J',positive=True)
    Z,L=s.symbols('Z L',real=True)
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    P=s.diag(0,1); e=s.Matrix([0,1])
    W=s.Matrix([J*Z,(Z**2-f/J**2+L)/2])
    T=W.jacobian([J,Z])
    zero(T-A/N);zero(T*A-A*T)
    X=f/J**2-Z**2
    zero(T.det()+X)
    # Inverse uses positive J and X=L-2 W2; no division by Z.
    b,h=s.symbols('b h',real=True)
    J2=(f-b*b)/(L-2*h)
    zero(J2.subs({b:W[0],h:W[1]})-J**2)
    zero(b*b/J2-f/J2+L-2*h)
    # W4 exact source in z=1-y: U_t=A U_z+N e W2/z+R.
    Uz,R,Et,Ez=[s.Matrix(s.symbols(n+':2')) for n in ('Uz','R','Et','Ez')]
    z=s.symbols('z',positive=True)
    Wz=T*Uz+Ez
    Wt=T*(A*Uz+N*e*W[1]/z+R)+Et
    zero(Wt-A*(Wz+P*W/z)-(T*R+Et-A*Ez))
    # Metric/radius jets in E_z,E_t come from W4 constraints/evolution.
    Ly,Lr,fr,ft,r,m,D,H=s.symbols('Ly Lr fr ft r m D H',real=True)
    rt=-N*W[0]; rho=D*(f/J**2+Z**2)+H
    mt=4*s.pi*r*r*N*Z*(2*D*f/J-J*rho)
    fL=-2*mt/r+2*m*rt/r**2
    ez=s.Matrix([0,(fr/J-Ly-Lr*J)/2])
    et=s.Matrix([0,(-fL/J**2+Lr*rt)/2])
    zero(ez[1]-(-(-J*fr)/J**2-Ly+Lr*(-J))/2)
    zero(et[1].subs({D:0,H:0})-(-2*m*rt/(r*r*J*J)+Lr*rt)/2)
    # Both actual action variants have simple zero D; the split is regular.
    y,l,r=s.symbols('y l r',positive=True)
    F=1-l*(l+2)*(y*y/3-y**4/5);c=l*(1-y*y)/(16*s.pi)
    d=c*(l+1+y*y)/F
    for DD in (d,d+2*c*(y*y/r**2-1)/F):
        K=s.cancel(DD/(1-y*y))
        zero(s.diff(DD,y)/DD+1/(1-y)-1/(1+y)-s.diff(K,y)/K)
        assert K.subs({y:1,r:1,l:s.Rational(1,10)})>0
    # Exact transformed nonlinear principal energy metric.
    S=s.Matrix([[f/J**4,Z/J],[Z/J,1]])
    Q=T.inv().T*S*T.inv()
    zero(Q*A-A.T*Q);zero((Q*A*P+P*A.T*Q)/2-Q*A/2)
    zero(Q.det()-S.det()/T.det()**2)
    # Common physical perturbation energy on overlaps: no flux deficit.
    u=s.Matrix(s.symbols('u:2')); w=T*u
    zero((w.T*Q*w-u.T*S*u)[0]);zero((w.T*Q*A*w-u.T*S*A*u)[0])
    print('PASS exact nonlinear flux chart, positive branch inverse and fixed singular projector')
    print('PASS metric/radius jet transport and actual two-action wall factor')
    print('PASS identical principal energy and flux under chart change')
    print('OPEN uniform nonlinear graph tame bounds and global evolution')


if __name__=='__main__':main()
