"""Exact original-source geometry welds: moving Nambu/Kottler, TOV, KK, Ward.
Conditional geometric identities; no physical calibration or PDE existence.
"""
import sympy as s


def zero(x):
    assert s.factor(s.cancel(x)) == 0, x


def nambu():
    R,M,Li,Lo,a=s.symbols('R M Li Lo a', positive=True)
    fm=1-Li*R**2/3; fp=1-2*M/R-Lo*R**2/3
    d=fm-fp; w=a*R
    bm=(d+w*w)/(2*w); bp=(d-w*w)/(2*w)
    V=s.factor(fp-bp*bp); acc=-s.diff(V,R)/2
    zero(bm-bp-w);zero(bm*bm-fm+V);zero(bp*bp-fp+V)
    # Israel mixed temporal eigenvalues on positive outward roots.
    for f,b in ((fm,bm),(fp,bp)):
        zero((acc+s.diff(f,R)/2)/b-s.diff(b,R))
    zero(s.diff(bp-bm,R)+a)
    # Original master Nambu fixture: 8pi sigma=1/4, a=4pi sigma=1/8.
    pars={M:s.Rational(2,9),Li:s.Rational(21,64),Lo:s.Rational(19,48),a:s.Rational(1,8)}
    U=V.subs(pars);r0=s.Integer(2)
    zero(U.subs(R,r0));zero(s.diff(U,R).subs(R,r0))
    curvature=s.factor(s.diff(U,R,2).subs(R,r0));assert curvature<0
    print('Nambu original potential curvature at R=2:',curvature)
    for r in (s.Rational(199,100),s.Rational(201,100)):
        vals=pars|{R:r};q=-V.subs(vals)
        assert q>0 and min(fm.subs(vals),fp.subs(vals),bm.subs(vals),bp.subs(vals))>0
        # Both signs of proper radial velocity have the same constant stress.
        for sign in (-1,1):
            v=sign*s.sqrt(q);zero(v*v+V.subs(vals))
        print('Nambu admitted moving initial radius',r,'proper speed squared',q)
    # Exterior local static observer, fixed mass and Lambda, independent of shell velocity.
    ro=s.Rational(21,10);fe=fp.subs(pars|{R:ro});assert fe>0
    held=s.diff(fp,R).subs(pars|{R:ro})/(2*s.sqrt(fe))
    assert held<0 # inward support acceleration, outward initial free fall
    tidal_rad=2*M/R**3+Lo/3;tidal_tan=-M/R**3+Lo/3
    zero(R**3*(tidal_rad-tidal_tan)/3-M);zero(tidal_rad+2*tidal_tan-Lo)
    print('Nambu exterior lapse squared',fe,'signed held acceleration',held)
    return curvature


def tov():
    f,R,v,acc,delta,M=s.symbols('f R v acc delta M',real=True)
    c=f-v*v/f;fr=2*M/R**2;nu=M/(R**2*f)
    # Equal instantaneous mass, lapse, spatial jet and wall acceleration.
    # delta is interior fixed-coordinate f_t minus exterior f_t=0.
    gt=lambda ft:ft/(2*f)+2*nu*v-ft*v*v/(2*f**3)
    gr=lambda ft:f*f*nu-ft*v/f-fr*v*v/(2*f)
    numerator=lambda ft:acc+gr(ft)-v*gt(ft)
    zero(numerator(delta)-numerator(0)+delta*v*(3*f*f-v*v)/(2*f**3))
    # Multiply K_tau jump by c^(3/2) to avoid fractional powers.
    zero((numerator(delta)-numerator(0))*2*f**3+delta*v*(3*f*f-v*v))
    # Source at the actual material wall: D,H=0 and bounded jets.
    D,H,Z,J,N=s.symbols('D H Z J N',real=True)
    rho=D*(f/J**2+Z*Z)+H;p=D*(f/J**2+Z*Z)-H
    ft=-16*s.pi*R*D*f*N*Z/J
    for x in (rho,p,ft):zero(x.subs({D:0,H:0}))
    # m_t=-R f_t/2, m_r=4pi R^2 rho: material mass derivative.
    mdot=-R*ft/2+v*4*s.pi*R**2*rho
    zero(mdot.subs({D:0,H:0}))
    # Nonzero residual cannot generally be hidden by an equal instantaneous mass.
    assert numerator(delta).subs({f:1,v:s.Rational(1,2),delta:1})!=numerator(0).subs({f:1,v:s.Rational(1,2)})
    print('TOV exact moving mass/traction/Israel weld and time-jet residual coefficient')


def kk():
    q,p,v,A,u,qy,Ay,gy=s.symbols('q p v A u qy Ay gy',real=True)
    g=s.symbols('g',real=True)
    L=(g*u*u+q*(v+A*u)**2)/2
    zero(s.diff(L,v).subs(v,p/q-A*u)-p)
    zero((2*L-g*u*u).subs(v,p/q-A*u)-p*p/q)
    dy=s.diff(L,g)*gy+s.diff(L,q)*qy+s.diff(L,A)*Ay
    zero(dy.subs(v,p/q-A*u)-(gy*u*u/2+p*p*qy/(2*q*q)+p*Ay*u))
    # Trace reversed five-dimensional Einstein equation on the orthogonal frame.
    Sh,Tn,k=s.symbols('Sh Tn k',real=True)
    Rh=k*(Sh-4*(Sh+Tn)/3);Rn=k*(Tn-(Sh+Tn)/3)
    zero((Rh+Rn)+2*k*(Sh+Tn)/3)
    zero(Rh-(Rh+Rn)*2-k*Sh);zero(Rn-(Rh+Rn)/2-k*Tn)
    print('KK non-Killing signed momentum, pointwise cone and full trace inverse')


def ward():
    # Generic Gram Lagrangian L(phi, X_ab) in a flat local inertial frame.
    # X_ab=eta^{mu nu} w_a_mu w_b_nu, phase a=0 with w=dtheta-eA.
    # Independent arbitrary first and second constitutive derivatives.
    n=3;d=4;e=s.symbols('e',real=True);eta=[-1,1,1,1]
    w=s.Matrix(n,d,lambda a,i:s.Symbol(f'w{a}{i}'))
    B=s.Matrix(n,n,lambda a,b:s.Symbol(f'B{min(a,b)}{max(a,b)}'))
    F=s.Matrix(d,d,lambda i,j:0 if i==j else (1 if i<j else -1)*s.Symbol(f'F{min(i,j)}{max(i,j)}'))
    dw=[s.Matrix(d,d,lambda i,j:s.Symbol(f'h{a}{min(i,j)}{max(i,j)}')-(e*F[i,j]/2 if a==0 else 0)) for a in range(n)]
    # P_a^mu=2 B_ab w_b^mu. Divergence of stress -P^mu w_nu+delta L;
    # derivative of B is contained in divP and need not be restricted.
    P=2*B*w*s.diag(*eta);divP=s.Matrix(s.symbols('divP:3'));Lphi=s.Matrix([0,*s.symbols('Lphi:2')]);J=e*P[0,:]
    for nu in range(d):
        Lnu=sum(Lphi[a]*w[a,nu] for a in range(n))+sum(P[a,mu]*dw[a][nu,mu] for a in range(n) for mu in range(d))
        divT=-sum(divP[a]*w[a,nu] for a in range(n))-sum(P[a,mu]*dw[a][mu,nu] for a in range(n))+Lnu
        target=sum((Lphi[a]-divP[a])*w[a,nu] for a in range(n))-sum(F[nu,mu]*J[mu] for mu in range(d))
        zero(divT-target)
    # Lorentz force of the Maxwell sector with div F = J cancels exactly.
    # All four signed components required, not only energy.
    print('same-action Gram/charged phase Ward: four exact exchange components')


if __name__=='__main__':
    nambu();tov();kk();ward()
    print('PASS symbolic geometry identities only; no source/PDE/physical promotion')
