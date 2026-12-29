"""W6: flux-variable time graph and collar traces for W5 linearization.
Conditional smooth compatible background, bounded coefficient jets, signed
inner-face energy flux and constraint anchors retained; no nonlinear IBVP.
"""
import sympy as s


def zero(a):
    if isinstance(a,s.MatrixBase):
        assert a.applyfunc(s.cancel)==s.zeros(*a.shape),a
    else: assert s.cancel(a)==0,a


def main():
    N,f,J=s.symbols('N f J',positive=True); Z=s.symbols('Z',real=True)
    A=N*s.Matrix([[Z,J],[f/J**3,Z]])
    H=s.Matrix([[f/J**4,Z/J],[Z/J,1]]); P=s.diag(0,1)
    X=f/J**2-Z**2
    # w=A*u, G=partial_z+P/z. The singular projector is now constant.
    Q=A.inv().T*H*A.inv(); sym=lambda M:(M+M.T)/2
    zero(Q*A-A.T*Q); zero(sym(Q*A*P)-Q*A/2)
    zero(Q.det()-H.det()/A.det()**2)
    zero(A.det()+N*N*X)
    # Exact weighted divergence: D=z*k, leaving only regular k_z.
    z,k,kz=s.symbols('z k kz',positive=True)
    zero(-(k+z*kz)*Q*A/2+k*sym(Q*A*P)+z*kz*Q*A/2)
    # Time commutation with G fixed; reconstruct G*w from equation.
    # Independent nonsymmetric matrices ensure order matters.
    a=s.Matrix([[2,3],[1,4]]); at=s.Matrix([[1,2],[-3,1]])
    b=s.Matrix([[3,1],[2,-1]]); bt=s.Matrix([[0,1],[4,2]])
    c=s.Matrix([[1,2,3],[3,1,0]]); ct=s.Matrix([[2,0,1],[-1,3,1]])
    w,v,g,gt,h,ht=[s.Matrix(s.symbols(name+':2')) for name in ('w','v','g','gt','h','ht')]
    V,Vt=[s.Matrix(s.symbols(name+':3')) for name in ('V','Vt')]
    T=at*a.inv()
    raw=a*gt+at*g+b*v+bt*w+c*Vt+ct*V+ht
    comm=a*gt+(b+T)*v+(bt-T*b)*w+c*Vt+(ct-T*c)*V+ht-T*h
    zero(raw.subs(dict(zip(g,a.inv()*(v-b*w-c*V-h))))-comm)
    # First graph G w=g: w1'=g1, (z*w2)'=z*g2. Nonzero homogeneous
    # w2=C/z is excluded by weighted L2. Cauchy-Schwarz controls w2.
    delta,eps=s.symbols('delta eps',positive=True)
    zero(s.integrate(z,(z,0,delta))-delta**2/2)
    assert s.limit(s.integrate(1/z,(z,eps,1)),eps,0,dir='+')==s.oo
    zero(s.integrate(s.log(delta/z),(z,0,delta))-delta)
    # Anchor chosen by weighted averaging on [delta/2,delta].
    zero(s.integrate(z,(z,delta/2,delta))-3*delta**2/8)
    # Weighted Hardy for w2/z and unweighted Hardy after one more graph.
    # If F'=z*g2, integrate z^-3 F² or z^-4 F² by parts.
    F=s.Function('F')(z)
    for power,constant in ((3,s.Integer(1)),(4,s.Rational(2,3))):
        zero(s.diff(F**2*z**(1-power),z)-(1-power)*F**2*z**(-power)-2*F*F.diff(z)*z**(1-power))
        zero(2/s.Integer(power-1)-constant)
    # First graph still does not control w1 trace: log-log divergence
    # with finite weighted derivative, witnessed by explicit integrals.
    a=s.symbols('a',positive=True)
    assert s.limit(s.log(s.log(1/eps)),eps,0,dir='+')==s.oo
    cost=s.integrate(1/(z*s.log(z)**2),(z,eps,s.exp(-1)))
    zero(cost-1-1/s.log(eps))
    assert s.limit(cost,eps,0,dir='+')==1
    # Second graph: unweighted g gives continuous w1, and |w2| <=
    # sqrt(z/3)||g2||_L2(0,z). The radius trace is already paid at graph 1.
    zero(s.integrate(z*z,(z,0,delta))-delta**3/3)
    print('PASS actual W5 flux symmetrizer and exact bounded time commutator')
    print('PASS weighted graph primitive, two Hardy identities, first-graph trace refusal')
    print('PASS unweighted second-graph trace constants; signed inner flux retained')
    print('OPEN uniform nonlinear coefficients, centre-to-collar energy, nonlinear iteration')


if __name__=='__main__':main()
