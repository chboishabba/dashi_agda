"""Source-specific whole-system finite equations before inverse optimization.

Rational symbolic phasors: exact balance, actual current constraints and
source/receiver backreaction. Not physical source admission. Reuse existing
planetary motion, coarse DC cycle, planar and SI shell owners as appropriate.
"""
import sympy as S
from solar_earth_planetary_motion_work import mutual_work,flux_derivative
from solar_coarse_joint_budget import source_cycle

def zero(M):
    if isinstance(M,S.MatrixBase):return all(S.simplify(x)==0 for x in M)
    return S.simplify(M)==0

def closed_ports(Z,v,K,Q):
    """Same source, network impedance and physically allowed currents.
    K spans allowed current coordinates (e.g. closed graph cycles).
    Q is the useful dissipative part in physical branch coordinates.
    Reactions orthogonal to allowed currents do no work.
    """
    Z,v,K,Q=map(S.Matrix,(Z,v,K,Q));n=Z.rows
    if Z.shape!=(n,n) or v.shape!=(n,1) or Q.shape!=(n,n) or K.rows!=n or K.rank()!=K.cols:
        raise ValueError('carrier shape')
    R=(Z+Z.H)/2
    if Q!=Q.H or Q.is_positive_semidefinite is not True or (R-Q).is_positive_semidefinite is not True:
        raise ValueError('unpaid dissipation')
    G=K.H*Z*K
    if G.det().is_zero is not False:raise ValueError('singular constrained response')
    x=G.inv()*K.H*v;i=K*x;reaction=v-Z*i
    assert zero(K.H*reaction)
    source=S.simplify(S.re((i.H*v)[0]))
    useful=S.simplify((i.H*Q*i)[0])
    loss=S.simplify((i.H*(R-Q)*i)[0])
    assert zero(source-useful-loss)
    return dict(current=i,reaction=reaction,source=source,useful=useful,loss=loss,
                physical_admission=False)

def ground_return(edges,incidence,emf,resistance,load):
    """Closed conductor/Earth return graph. emf is integrated impressed
    field along each branch in SAME oriented circuit, not |E| times all lengths.
    Each branch R includes its actual contact/return contribution.
    """
    D=S.Matrix(incidence);v=S.Matrix(emf)
    if D.cols!=len(edges) or len(set(edges))!=len(edges):raise ValueError('edge IDs')
    if any(sum(D[:,j])!=0 or list(D[:,j]).count(1)!=1 or list(D[:,j]).count(-1)!=1
           or any(x not in (-1,0,1) for x in D[:,j]) for j in range(D.cols)):
        raise ValueError('oriented incidence')
    basis=D.nullspace()
    if not basis:raise ValueError('no closed current path')
    K=S.Matrix.hstack(*basis);assert D*K==S.zeros(D.rows,K.cols)
    R=S.diag(*map(S.sympify,resistance));Q=S.diag(*map(S.sympify,load))
    if R.shape!=(D.cols,D.cols) or Q.shape!=R.shape:raise ValueError('branch dimensions')
    r=closed_ports(R+Q,v,K,Q)
    assert zero(D*r['current'])
    return r

def coupled_exciter(w,primary_R,primary_L,secondary_R,secondary_L,M,load,drive,ambient=0):
    """Two mutually linked circuits: active excitation OR ambient forcing.
    The primary current is NOT prescribed independently of receiver current.
    Static geometry per phasor; changing M requires mutual_work ledger.
    """
    w,Rs,Ls,Rr,Lr,M,Q=map(S.sympify,(w,primary_R,primary_L,secondary_R,secondary_L,M,load))
    if any(x.is_positive is not True for x in (w,Rs,Ls,Rr,Lr,Q,Ls*Lr-M*M)):
        raise ValueError('passive SPD domain')
    Z=S.Matrix([[Rs+S.I*w*Ls,S.I*w*M],[S.I*w*M,Rr+Q+S.I*w*Lr]])
    v=S.Matrix([drive,ambient]);r=closed_ports(Z,v,S.eye(2),S.diag(0,Q))
    i=r['current'];primary=S.simplify(S.re(S.conjugate(i[0])*v[0]))
    natural=S.simplify(S.re(S.conjugate(i[1])*v[1]))
    assert zero(primary+natural-r['source'])
    # Actual secondary Schur reduction, including primary feedback.
    z=Z[1,1]-Z[1,0]*Z[0,1]/Z[0,0]
    e=v[1]-Z[1,0]*v[0]/Z[0,0]
    assert zero(z*i[1]-e)
    return dict(r,primary_work=primary,ambient_work=natural,net_after_primary=S.simplify(r['useful']-primary),
                reduced_impedance=z,reduced_emf=e)

def modal_loaded(V,Z,T,Rc,L,a):
    """Same loaded shell/planar source carrier.
    V maps incident modes to open field, Z maps exterior current to field
    drop, T traces field into finite port efforts, T^H returns port currents.
    All power coordinates must be compatible; caller supplies SI normalization.
    L is load impedance, Rc collector series loss. No independent area factor.
    """
    V,Z,T,Rc,L,a=map(S.Matrix,(V,Z,T,Rc,L,a))
    if Z.rows!=Z.cols or V.rows!=Z.rows or T.cols!=Z.rows or Rc.shape!=(T.rows,T.rows) or L.shape!=Rc.shape:
        raise ValueError('modal chart')
    if Rc!=Rc.H or Rc.is_positive_semidefinite is not True:raise ValueError('collector loss')
    Rload=(L+L.H)/2
    if Rload.is_positive_semidefinite is not True or ((Z+Z.H)/2).is_positive_semidefinite is not True:
        raise ValueError('passive port')
    v=V*a;Vp=T*v;Zp=T*Z*T.H+Rc
    r=closed_ports(Zp+L,Vp,S.eye(T.rows),Rload)
    i=r['current'];j=T.H*i;e=v-Z*j
    assert zero(T*e-(Rc+L)*i)
    assert zero((i.H*T*e)[0]-(j.H*e)[0])
    return dict(r,field=e,exterior_current=j,open_field=v,port_impedance=Zp)

def modal_return(V,Z,T,Rc,L,a,D):
    """W0/W2 same exterior field AND closed current graph. D is physical
    incidence including Earth return; T traces the SAME branch efforts.
    No electrostatic gradient can drive a closed cycle on its own."""
    V,Z,T,Rc,L,a,D=map(S.Matrix,(V,Z,T,Rc,L,a,D))
    if D.cols!=T.rows:raise ValueError('return chart')
    if any(sum(D[:,j])!=0 or list(D[:,j]).count(1)!=1 or list(D[:,j]).count(-1)!=1
           or any(x not in (-1,0,1) for x in D[:,j]) for j in range(D.cols)):
        raise ValueError('oriented incidence')
    basis=D.nullspace()
    if not basis:raise ValueError('no closed return')
    K=S.Matrix.hstack(*basis)
    v=V*a;Zp=T*Z*T.H+Rc;Q=(L+L.H)/2
    if Rc!=Rc.H or Rc.is_positive_semidefinite is not True or ((Z+Z.H)/2).is_positive_semidefinite is not True:
        raise ValueError('unpaid source or conductor loss')
    r=closed_ports(Zp+L,T*v,K,Q);i=r['current'];j=T.H*i;e=v-Z*j
    assert zero(D*i) and zero(K.H*(T*e-(Rc+L)*i))
    assert zero((i.H*T*e)[0]-(j.H*e)[0])
    return dict(r,field=e,exterior_current=j,allowed_currents=K,
                loop_reaction=T*e-(Rc+L)*i)

def constrained_energy(Hmm,Hmf,Hff,L,x):
    """Gravity-worker donor: forced physical lift versus free stationary
    elimination. Same Hessian and observation, no arbitrary positive repair.
    This is a finite algebraic discriminator, not Einstein/KK admission.
    """
    A,B,D,L,x=map(S.Matrix,(Hmm,Hmf,Hff,L,x))
    if A!=A.H or D!=D.H or D.is_positive_definite is not True or B.shape!=(A.rows,D.rows):
        raise ValueError('positive independent fibre')
    schur=A-B*D.inv()*B.H
    lift=A+B*L+L.H*B.H+L.H*D*L
    full=A.row_join(B).col_join(B.H.row_join(D));z=x.col_join(L*x)
    assert zero((z.H*full*z)[0]-(x.H*lift*x)[0])
    residual=L+D.inv()*B.H
    assert zero(lift-schur-residual.H*D*residual)
    return dict(free=schur,forced=lift,gap=residual.H*D*residual)

def fixture():
    # Three-edge source, conductor, Earth return; closed path is mandatory.
    D=S.Matrix([[-1,0,1],[1,-1,0],[0,1,-1]])
    a=ground_return(['source','wire','earth'],D,[3,0,0],[1,1,1],[0,0,3])
    assert a['useful']==S.Rational(3,4) and a['current']==S.Matrix([S.Rational(1,2)]*3)
    # Conservative potential on complete loop cannot deliver power.
    assert ground_return(['source','wire','earth'],D,D.T*S.Matrix([1,2,3]),[1]*3,[0,0,3])['useful']==0
    # Active-only exciter cannot export net positive energy; ambient path
    # retained separately; zero coupling rejects primary-to-secondary transfer.
    a=coupled_exciter(2,1,3,1,3,1,1,1)
    assert a['net_after_primary']<0
    assert coupled_exciter(2,1,3,1,3,0,1,1)['useful']==0
    assert coupled_exciter(2,1,3,1,3,1,1,0,1)['useful']>0
    mutual_work()
    a=modal_loaded([[1,0],[0,1]],[[2,1],[1,2]],[[1,1]],[[1]],[[2]],[[1],[1]])
    assert a['useful']==S.Rational(8,81)
    # Loaded field, all three physical branch efforts on same current loop.
    a=modal_return(S.eye(3),S.eye(3),S.eye(3),S.eye(3),S.eye(3),[3,0,0],D)
    assert a['current']==S.Matrix([S.Rational(1,3)]*3) and a['useful']==S.Rational(1,3)
    a=modal_return(S.eye(3),S.eye(3),S.eye(3),S.eye(3),S.eye(3),D.T*S.Matrix([1,2,3]),D)
    assert a['useful']==0
    # Same original forced lift and free minimum may have opposite sign.
    a=constrained_energy([[-1]],[[1]],[[2]],[[1]],[[1]])
    assert a['free']==S.Matrix([[-S.Rational(3,2)]]) and a['forced']==S.Matrix([[3]])
    # Existing DC source-backaction and complete capacitor cycle.
    a=source_cycle([1,1],1,1,1,S.Rational(1,3),1,1,S.Rational(1,2))
    assert a['restored'] and a['work']['receiver']==S.Rational(1,12)
    print('PASS whole-system source/return, exciter backreaction, modal reciprocity, forced-lift and DC cycle fixtures',flush=True)
if __name__=='__main__':fixture()
