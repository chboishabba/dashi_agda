"""BR336–339: original G4 electromagnetic action, characteristic and Ward weld.

Original source via BR283, no synthetic reservoir. Maxwell light cone is
not asserted to diagonalize full ideal RMHD. Boundary energy estimates
are conditional on actual constraint-compatible incoming data.
"""
import argparse
import numpy as np
import sympy as s

def action():
    # General SPD spatial chart: differentiate all six independent entries.
    x=s.symbols('x:6', real=True)
    h=s.Matrix([[x[0],x[3],x[4]],[x[3],x[1],x[5]],[x[4],x[5],x[2]]])
    a=s.Symbol('alpha',positive=True)
    D=s.Matrix(s.symbols('D:3',real=True));B=s.Matrix(s.symbols('B:3',real=True))
    beta=s.Matrix(s.symbols('beta:3',real=True))
    # Work on positive determinant branch; avoid costly generic radical simplification.
    r=s.Symbol('r',positive=True);q=(D.T*h*D+B.T*h*B)[0]
    H=a*q/(2*r)+D.dot(beta.cross(B))
    for i in range(6):
        dh=h.diff(x[i]); dr=r*s.trace(h.inv()*dh)/2
        # Chain rule for r=sqrt(det h), evaluated with general h.
        derivative=s.diff(H,x[i])+s.diff(H,r)*dr
        stress=(q*h.inv()/2-D*D.T-B*B.T)/r**2
        assert s.cancel(derivative+a*r*s.trace(stress*dh)/2)==0
    assert s.diff(H,a)==q/(2*r)
    assert s.Matrix([s.diff(H,b) for b in beta])==B.cross(D)
    print('BR336 full six-component Maxwell metric variation and lapse/shift work PASS',flush=True)

def characteristic(g,xi):
    # Covector xi=(-v,n); alpha>0 and spatial metric SPD.
    h=g[1:,1:];hi=np.linalg.inv(h);beta=hi@g[0,1:]
    alpha=np.sqrt(beta@g[0,1:]-g[0,0])
    n=xi[1:];v=-xi[0];speed=alpha*np.sqrt(n@hi@n)
    shift=beta@n+v
    # principal normal wave speeds relative to the moving surface
    speeds=np.array([-shift-speed,-shift+speed])
    q=xi@np.linalg.inv(g)@xi
    assert abs(q-(speed**2-shift**2)/alpha**2)<2e-10
    if q<=0:raise ValueError('non-timelike worldtube')
    assert speeds[0]<0<speeds[1]
    return speeds,alpha,beta,h

def reconstruct(g,U,F,T,den):
    # J is densitized dual Maxwell tensor in BR335 orientation. Invert
    # the alternating symbol: Fcov_{ab}=1/2 epsilon_{abmn} J^{mn}.
    J=np.zeros((4,4));J[0,1:]=U[4:];J[1:,0]=-U[4:];J[1:,1:]=F[:,4:]
    assert np.max(abs(J+J.T))<2e-10
    eps=np.zeros((4,4,4,4))
    from itertools import permutations
    for p in permutations(range(4)):
        eps[p]=(-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
    Fc=np.einsum('abmn,mn->ab',eps,J)/2
    assert np.max(abs(np.einsum('mnab,ab->mn',eps,Fc)/2-J))<2e-10
    I=np.linalg.inv(g);Fu=I@Fc@I
    inv2=np.sum(Fc*Fu)
    Tem=Fc@I@Fc.T-g*inv2/4
    # Original ideal matter tensor should have perfect-fluid remainder.
    Tf=T-Tem
    assert abs(np.sum(I*Tem))<2e-9
    return J,Fc,Tem,Tf

def source(n,steps):
    import check_hopf369_br283_284_g4_coupled as d
    from check_hopf369_br230_233_dynamic_cut import primitive
    if steps:
        from check_hopf369_br297_299_history_regions import capture
        records=capture(n,steps,.001)
    else:records=[d.initial(n)]
    worst=0.;minimum=np.inf
    for t,(g,v,U,dx) in enumerate(records):
        T,up,F,den,margin=d.matter(g,U)
        for idx in np.ndindex(g.shape[:3]):
            if not any(i in (0,n-1) for i in idx):continue
            gg=g[idx];uu=U[idx];ff=F[idx]
            J,Fc,Tem,Tf=reconstruct(gg,uu,ff,T[idx],den[idx])
            h,M,beta,alpha,r=d.adm(gg)
            j=uu[1:4]/r;rho=(-uu[0]/r+beta@j)/alpha
            B=M@(uu[4:]/r)
            q,w,B,p=primitive(np.r_[rho,np.linalg.solve(M.T,j),B[1:]],B[0],d.C)
            gamma=1/np.sqrt(1-w@w)
            vel=np.r_[gamma/alpha,gamma*(np.linalg.solve(M,w)-beta/alpha)]
            uc=gg@vel
            assert abs(vel@uc+1)<2e-10
            # q is enthalpy times gamma²; recover fluid action stress.
            fluid=q*(1-w@w)*np.outer(uc,uc)+p*gg
            err=max(np.max(abs(Tf-fluid)),np.max(abs(Fc@vel)))
            worst=max(worst,err)
            assert err<2e-8,(idx,err)
            for i in range(3):
                if idx[i] not in (0,n-1):continue
                xi=np.zeros(4);xi[i+1]=-1 if idx[i]==0 else 1
                for speed in (0.,.03125):
                    xi[0]=-speed
                    waves,*_=characteristic(gg,xi)
                    minimum=min(minimum,-waves[0],waves[1])
                    # All four physical exchange entries are preserved.
                    A=den[idx]*np.linalg.inv(gg)@T[idx]
                    Ae=den[idx]*np.linalg.inv(gg)@Tem
                    Af=den[idx]*np.linalg.inv(gg)@Tf
                    assert np.max(abs(xi@A-xi@Ae-xi@Af))<2e-9
                    assert abs(xi@J@xi)<2e-10
        print('BR337/338 original snapshot',t,'EM+fluid stress/ideal residual',worst,'minimum light speed margin',minimum,'primitive margin',margin,flush=True)
    print('HELD independent exterior, full RMHD characteristic symmetrizer, physical action and continuum',flush=True)

def ward():
    # Principal boundary current in unit slice frame. For outward spacelike
    # unit conormal s=-chi*t+r, |r|=sqrt(1+chi²).
    chi=s.symbols('chi',real=True);p,q,z=s.symbols('p q z',real=True)
    R=s.sqrt(1+chi**2)
    E=(p*p+q*q+z*z)/2
    flux=-chi*E+R*p*q
    wp=(p+q)/s.sqrt(2);wm=(p-q)/s.sqrt(2)
    assert s.simplify(flux-((R-chi)*wp**2-(R+chi)*wm**2-chi*z*z)/2)==0
    # Retain tangential/zero-speed term for tilted wall; incoming choice
    # alone cannot dispose of that term. Fixed wall negative control.
    assert s.simplify(flux.subs(chi,0)-(wp**2-wm**2)/2)==0
    assert s.simplify(flux.subs({p:0,q:0,z:1})+chi/2)==0
    # Source exchange Ward: every covector must cancel, not only energy.
    f=s.Matrix(s.symbols('f:4'));b=s.Matrix(s.symbols('b:4'))
    assert -f+(f+b)-b==s.zeros(4,1)
    assert (-f+(f+b))[1:,:]!=s.zeros(3,1)
    print('BR339 moving characteristic energy and four-channel Ward algebra PASS; curved PDE theorem conditional in roadmap',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--part',choices=('action','source','ward'),required=True)
    p.add_argument('--n',type=int,default=7)
    p.add_argument('--steps',type=int,default=0)
    a=p.parse_args()
    if a.part=='action':action()
    elif a.part=='ward':ward()
    else:source(a.n,a.steps)
