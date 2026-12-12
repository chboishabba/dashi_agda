"""W19: endpoint graph estimates and material-coordinate receiver coefficients.
Local regression of exact algebra and finite controls, not a PDE or F8 run.
"""
import numpy as np
import sympy as s


def background(t,dim):
    if dim==5:
        a=np.diag([-1.,1.,1.,1.,1.]);factor=-1.
    elif dim==4:
        a=np.diag([0.,1.,1.,1.]);factor=t**-2
    else:raise ValueError('unsupported curvature dimension')
    return factor*(np.einsum('ac,bd->abcd',a,a)-np.einsum('ad,bc->abcd',a,a))


def boost_action(R,v):
    # Coefficient of the degree-two, rotation-free Lorentz transformation.
    n=R.shape[0];B=np.zeros((n,n),dtype=np.result_type(R,v));B[1:4,0]=B[0,1:4]=v
    out=np.zeros_like(R,dtype=B.dtype)
    for j in range(4):
        x=np.moveaxis(R,j,0)
        out+=np.moveaxis(np.einsum('ai,a...->i...',B,x),0,j)
    return out


def material_readout(t,k,P,m,mv,curvature):
    """Input mode coefficients, fixed n=0, same source clock and orientation.
    phi=t+eps²u, X=x+eps²v/t; label-flow and clock-normal are distinct.
    Readout at fixed material clock and labels, not proper-time transport.
    """
    if np.max(abs(P[4,:4]))>1e-12:raise ValueError('wall mixed-normal gauge not satisfied')
    u=m[0];v=m[1:];vel=mv[1:]-v/t;shift=P[1:4,0]
    grad=np.array([0,0,1j*k*u/t])
    label=shift/2-vel;clock=-shift/2-grad
    out=dict(label_boost=label,clock_boost=clock,relative_boost=label-clock,
             event_time_shift=-u,event_label_shift=-v/t,
             proper_time_rate_defect=P[0,0]/(-2)-mv[0])
    for name,b in (('label',label),('clock',clock)):
        for prefix,dim in (('bulk',5),('intrinsic',4)):
            R=curvature[prefix+'_riemann_tetrad'];W=curvature[prefix+'_weyl_tetrad']
            R0=background(t,dim)
            dt=2*u/t*R0 if dim==4 else np.zeros_like(R0)
            # Background Weyl vanishes; background AdS Riemann is Lorentz invariant.
            transformed=R+boost_action(R0,b)+dt
            out[name+'_'+prefix+'_riemann']=transformed
            out[name+'_'+prefix+'_weyl']=W.copy()
            out[name+'_'+prefix+'_tidal']=transformed[0,1:,0,1:]
    return out


def exact():
    y,a,p,d=s.symbols('y a p d',positive=True)
    # Minkowski scaling factors in weighted Lp; only the positive gaps are needed.
    assert s.integrate(y**s.Rational(1,2),(y,0,1))==s.Rational(2,3)
    for dim in (2,3):
        for pp in (2,6):
            assert s.integrate(y**s.Rational(dim-1,pp),(y,0,1))==1/(1+s.Rational(dim-1,pp))
    # Source-specific central/wall first graph inverses on all monomials.
    for j in range(2,15,2):
        assert s.integrate(y**(j+2),(y,0,a))*(j+3)/a**3==a**j
    for j in range(3,16,2):
        assert s.integrate(y**(j-2),(y,0,a))*(j-1)==a**(j-1)
    for j in range(1,16):
        assert s.integrate(y**j,(y,0,a))*(j+1)/a==a**j
    # Clock and label future velocity, coordinate/frame conversion to order 2.
    l,ut=s.symbols('l ut',real=True);m=s.Matrix(s.symbols('m:3'));v=s.Matrix(s.symbols('v:3'));g=s.Matrix(s.symbols('g:3'))
    eta=s.diag(-1,1,1,1);P=s.diag(l,s.zeros(3));P[0,1:]=m.T;P[1:,0]=m
    E=-eta*P/2
    label=s.Matrix([l/2,*(-v)]);clock=s.Matrix([l/2,*(-m-g)])
    assert label-E[:,0]==s.Matrix([0,*(m/2-v)])
    assert clock-E[:,0]==s.Matrix([0,*(-m/2-g)])
    for b in (label-E[:,0],clock-E[:,0]):
        B=s.zeros(4);B[0,1:]=b[1:,:].T;B[1:,0]=b[1:,:]
        assert B.T*eta+eta*B==s.zeros(4)
    assert s.expand((1-l/2)/(1+ut)).series(ut,0,2).removeO().subs(l,0)==1-ut
    print('PASS endpoint monomial inverse, frame boosts and material clock algebra')


def selftest():
    t=1.13;k=7.;rng=np.random.default_rng(19)
    P=np.zeros((5,5),complex);P[1:4,0]=P[0,1:4]=rng.normal(size=3);P[0,0]=.17
    m=rng.normal(size=4).astype(complex);mv=rng.normal(size=4).astype(complex)
    from scipy.linalg import expm
    b=P[1:4,0]/2-(mv[1:]-m[1:]/t)
    cur={prefix+'_'+kind+'_tetrad':np.zeros((dim,)*4,complex) for prefix,dim in (('bulk',5),('intrinsic',4)) for kind in ('riemann','weyl')}
    a=material_readout(t,k,P,m,mv,cur)
    np.testing.assert_allclose(a['label_bulk_riemann'],0,atol=1e-14)
    np.testing.assert_allclose(a['label_intrinsic_tidal'],0,atol=1e-14)
    np.testing.assert_allclose(a['clock_intrinsic_tidal'],0,atol=1e-14)
    assert np.linalg.norm(a['label_intrinsic_riemann']-a['clock_intrinsic_riemann'])>1e-3
    B=np.zeros((4,4),complex);B[0,1:]=B[1:,0]=b
    def direct(e):
        L=expm(e*B);R=background(t-e*m[0].real,4)
        return np.einsum('ai,bj,ck,dl,abcd->ijkl',L,L,L,L,R)
    h=1e-5
    np.testing.assert_allclose((direct(h)-direct(-h))/(2*h),a['label_intrinsic_riemann'],atol=1e-8,rtol=1e-8)
    z=material_readout(t,k,np.zeros_like(P),np.zeros_like(m),np.zeros_like(mv),cur)
    assert all(np.max(abs(x))==0 for x in z.values())
    print('PASS independent finite Lorentz/event shift, zero control, observer separation')


if __name__=='__main__':exact();selftest()
