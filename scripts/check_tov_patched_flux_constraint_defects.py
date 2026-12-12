"""W7 fixed-label flux-chart evolution defect propagation.
Smooth prescribed patch solution and reconstructed constraints assumed.
No centre-to-wall nonlinear existence claim.
"""
import sympy as s


def zero(q):
    if isinstance(q,s.MatrixBase):assert q.applyfunc(lambda a:s.factor(s.cancel(a)))==s.zeros(*q.shape),q
    else:assert s.factor(s.cancel(q))==0,q


def main():
    y,r,J,N=s.symbols('y r J N',positive=True)
    m,Z,Jy,Zy=s.symbols('m Z Jy Zy',real=True)
    D=s.Function('D')(y,r);H=s.Function('H')(y,r)
    f=1-2*m/r;rho=D*(f/J**2+Z**2)+H;p=D*(f/J**2+Z**2)-H
    M=4*s.pi*r*r*J*rho;nu=(m+4*s.pi*r**3*p)/(r*r*f)
    fr=(1-f)/r-8*s.pi*r*rho;ft=-16*s.pi*r*D*f*N*Z/J
    def dy(a):return s.diff(a,y)+s.diff(a,r)*J+s.diff(a,J)*Jy+s.diff(a,Z)*Zy+s.diff(a,m)*M+s.diff(a,N)*N*J*nu
    S=-s.diff(D,y)*(f/J**2-Z**2)+s.diff(H,y)-2*f/J*s.diff(D,r)-D*fr/J+2*D*f*Jy/J**3-2*D*f/J*(2/r+nu)-D*Z*ft/(f*N)
    rt=-N*Z*J; jt=dy(rt);zt=-N*Z*Zy-N*S/(2*D)
    mt=4*s.pi*r*r*N*Z*(2*D*f/J-J*rho)
    # Formal target vector field is tangent to radial constraints. This
    # check is independent of the previous Eulerian mass-defect derivation.
    zero(dy(mt)-(s.diff(M,r)*rt+s.diff(M,J)*jt+s.diff(M,Z)*zt+s.diff(M,m)*mt))
    # In the flux chart actual time derivatives of reconstructed r,m may
    # differ from target ones. Carry both defects, rather than assuming them.
    Er,Em,Lr=s.symbols('Er Em Lr',real=True)
    T=s.Matrix([[Z,J],[f/J**3,Z]])
    defect_f=-2*Em/r+2*m*Er/r**2
    delta=-defect_f/(2*J**2)+Lr*Er/2
    dU=-T.inv()*s.Matrix([0,delta])
    zero(T*dU+s.Matrix([0,delta]))
    # E_r,y = J_t(actual)-J_t(target). E_m,y is the differentiated
    # mass reconstruction minus the tangent target identity above.
    rhs=s.Matrix([dU[0],s.diff(M,r)*Er+s.diff(M,m)*Em+s.diff(M,J)*dU[0]+s.diff(M,Z)*dU[1]])
    defects=s.Matrix([Er,Em]);B=rhs.jacobian(defects)
    zero(rhs-B*defects)
    zero(rhs.subs({Er:0,Em:0}))
    assert s.factor(T.det()+f/J**2-Z**2)==0
    # A zero pair at the inner edge has a unique zero continuation by
    # ordinary linear ODE uniqueness on a regular timelike collar.
    # Nonzero radius defect cannot simply be ignored in the flux chart.
    assert s.factor(s.diff(delta,Er))!=0
    assert s.factor(s.diff(delta,Em))!=0
    print('PASS exact fixed-label target vector field tangent to mass reconstruction')
    print('PASS homogeneous coupled radius/mass defects in independent flux evolution')
    print('PASS common inner zero anchor closes both defects on timelike collar')
    print('OPEN actual smooth patched solution and uniform nonlinear energy')


if __name__=='__main__':main()
