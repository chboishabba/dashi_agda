"""W1 moving coupled flux + mechanical phase space, conditional dipole chart.

Far-field dipole approximation, not an asserted Sun-to-Earth mutual
inductance. Discrete-gradient step preserves the complete signed work
identity; implicit residuals retain mechanical reaction and both currents.
"""
import sympy as S
import numpy as np
from scipy.optimize import root

def dipole_mutual(position,source_axis,receiver_axis,source_area_turn,receiver_area_turn,mu_over_4pi):
    """Point dipole far-field mutual inductance. Position in source frame.
    Axes unit vectors, oriented area-turns in m². No near-field accuracy claim."""
    r,u,v=map(S.Matrix,(position,source_axis,receiver_axis))
    if any(x.shape!=(3,1) for x in (r,u,v)):raise ValueError('vector chart')
    if S.simplify(u.dot(u)-1)!=0 or S.simplify(v.dot(v)-1)!=0:raise ValueError('unit axes')
    r2=S.simplify(r.dot(r))
    if r2.is_positive is not True:raise ValueError('nonzero separation')
    return S.factor(mu_over_4pi*source_area_turn*receiver_area_turn*
                    (3*u.dot(r)*v.dot(r)/r2-u.dot(v))/r2**S.Rational(3,2))

def magnetic_inverse(q,Ls,Lr,M):
    """M is a geometry function; evaluate only SPD inductance charts."""
    m=M(*q);L=S.Matrix([[Ls,m],[m,Lr]])
    if S.sympify(Ls).is_positive is not True or S.simplify(L.det()).is_positive is not True:
        raise ValueError('inductance not SPD')
    return L.inv()

def discrete_flux(la,lb,Aa,Ab):
    """Symmetric discrete gradient of U=lambda^T A(q) lambda/2.
    Returns current and geometry-work contribution; exact even for large step."""
    a,b,A,B=map(S.Matrix,(la,lb,Aa,Ab))
    if A!=A.T or B!=B.T or a.shape!=b.shape or A.shape!=(a.rows,a.rows):
        raise ValueError('real symmetric chart')
    ib=(A+B)*(a+b)/4
    w=((a.T*(B-A)*a)[0]+(b.T*(B-A)*b)[0])/4
    du=((b.T*B*b)[0]-(a.T*A*a)[0])/2
    assert S.simplify(du-(ib.T*(b-a))[0]-w)==0
    return ib,S.simplify(w)

def geometry_gradient(q0,q1,la,lb,Afun):
    """Coordinate-increment discrete gradient (zero increment uses derivative).
    All q coordinates are real, e.g. separation, orientation, orbit angle."""
    a,b=map(S.Matrix,(la,lb));q0,q1=map(list,(q0,q1))
    if len(q0)!=len(q1):raise ValueError('geometry dimension')
    def energy(q):
        A=S.Matrix(Afun(*q))
        return ((a.T*A*a)[0]+(b.T*A*b)[0])/4
    q=q0.copy();out=[]
    for j in range(len(q)):
        d=S.simplify(q1[j]-q0[j])
        if d==0:
            t=S.Dummy('coordinate',real=True);z=q.copy();z[j]=t
            out.append(S.diff(energy(z),t).subs(t,q[j]))
        else:
            before=energy(q);q[j]=q1[j];out.append(S.cancel((energy(q)-before)/d))
        q[j]=q1[j]
    G=S.Matrix(out)
    assert S.simplify(G.dot(S.Matrix(q1)-S.Matrix(q0))-energy(q1)+energy(q0))==0
    return G

def exact_step(q0,q1,p0,p1,l0,l1,mass_inv,R,Q,v,external,h,Afun,potential):
    """Verify one exact mechanical + flux step supplied on a common chart.
    Constant positive mass metric; potential is a function of q.
    No imposed geometry work hidden: external generalized force is metered."""
    q0,q1,p0,p1,l0,l1,mass_inv,R,Q,v,external=map(S.Matrix,(q0,q1,p0,p1,l0,l1,mass_inv,R,Q,v,external))
    h=S.sympify(h)
    if h.is_positive is not True or mass_inv!=mass_inv.T or mass_inv.is_positive_definite is not True:
        raise ValueError('time or mass metric')
    if R!=R.T or Q!=Q.T or R.is_positive_semidefinite is not True or Q.is_positive_semidefinite is not True:
        raise ValueError('resistance')
    A0,A1=map(lambda q:S.Matrix(Afun(*q)),(q0,q1))
    if any(A!=A.T or A.is_positive_definite is not True for A in (A0,A1)):
        raise ValueError('magnetic metric')
    i,w=discrete_flux(l0,l1,A0,A1)
    G=geometry_gradient(q0,q1,l0,l1,Afun)
    # potential divided differences via same scalar quadratic helper.
    def pot(*q):return S.Matrix([[2*potential(*q)]])
    P=geometry_gradient(q0,q1,S.ones(1,1),S.ones(1,1),pot)
    u=mass_inv*(p0+p1)/2
    residual=S.Matrix.vstack(q1-q0-h*u,p1-p0-h*(external-G-P),l1-l0-h*(v-(R+Q)*i))
    def store(q,p,l,A):return (p.T*mass_inv*p)[0]/2+(l.T*A*l)[0]/2+potential(*q)
    delta=store(q1,p1,l1,A1)-store(q0,p0,l0,A0)
    drive=h*v.dot(i);mechanical=h*external.dot(u);heat=h*(i.T*R*i)[0];useful=h*(i.T*Q*i)[0]
    # Holds for arbitrary candidate endpoints after residual correction.
    defect=delta-drive-mechanical+heat+useful
    correction=G.dot(residual[:q0.rows,:])+P.dot(residual[:q0.rows,:])+u.dot(residual[q0.rows:2*q0.rows,:])+i.dot(residual[2*q0.rows:,:])
    assert S.simplify(defect-correction)==0
    return dict(residual=residual.applyfunc(S.simplify),delta_store=S.simplify(delta),drive=S.simplify(drive),
                mechanical=S.simplify(mechanical),heat=S.simplify(heat),useful=S.simplify(useful),
                magnetic_geometry_work=w,physical_admission=False)

def fixture():
    r=S.symbols('r',positive=True);t=S.symbols('t',real=True)
    M=dipole_mutual([0,0,r],[0,0,1],[S.sin(t),0,S.cos(t)],1,1,1)
    assert S.simplify(M-2*S.cos(t)/r**3)==0
    assert S.diff(M,r)==-6*S.cos(t)/r**4
    # Nontrivial moving flux identity with exact rational endpoints.
    A=lambda q:S.Matrix([[2,q],[q,2]])
    z=exact_step([0],[S.Rational(1,2)],[1],[1],[1,0],[0,1],[[1]],S.eye(2),S.diag(0,1),
                 [0,0],[0],S.Rational(1,2),A,lambda q:q*q/2)
    assert z['magnetic_geometry_work']==0 # equal endpoint individual diagonal forms
    # Static exact loaded state: external electrical drive pays heat+load.
    z=exact_step([0],[0],[0],[0],[1,1],[1,1],[[1]],S.eye(2),S.diag(0,1),
                 [2,4],[1],1,A,lambda q:q*q/2)
    assert z['residual']==S.zeros(4,1) and z['drive']==z['heat']+z['useful']
    print('PASS signed dipole geometry, moving magnetic/kinetic discrete-gradient identity and static loaded control',flush=True)
if __name__=='__main__':fixture()
