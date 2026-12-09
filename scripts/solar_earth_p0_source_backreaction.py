"""Power-normalized incident/outgoing modes, conditional passive spectral cut.
Fixed external incidence, variable internal source admission. Not physical Earth calibration.
"""
import numpy as np


def solve(M,H,J,R,K,a,omega,allow_roundoff=False):
    M,H,J,R,K,a=map(lambda x:np.asarray(x,complex),(M,H,J,R,K,a))
    n=len(M)
    if not all(np.isfinite(x).all() for x in (M,H,J,R,K,a)) or not np.isfinite(omega):
        raise ValueError('nonfinite')
    if any(x.shape!=(n,n) for x in (M,H,J,R)) or K.ndim!=2 or K.shape[0]!=n or a.ndim!=2 or a.shape[0]!=K.shape[1]:
        raise ValueError('coordinate mismatch')
    from solar_earth_p0_material_path import numerical_psd
    for x in (M,H,R):
        if not np.allclose(x,x.conj().T) or not numerical_psd(x,allow_roundoff):
            raise ValueError('nonpassive metric')
    if np.linalg.eigvalsh(M).min()<=0 or not np.allclose(J,-J.conj().T):
        raise ValueError('storage/exchange')
    A=H-J+1j*omega*M+R+K@K.conj().T
    if np.linalg.cond(A)>1e12: raise ValueError('reopen unresolved operator')
    V=2*np.linalg.solve(A,K); x=V@a
    S=np.eye(K.shape[1])-K.conj().T@V; b=S@a
    work=lambda y,L:float(np.vdot(y,L@y).real)
    incident=float(np.vdot(a,a).real); outgoing=float(np.vdot(b,b).real)
    env=work(x,H); receiver=work(x,R)
    W=V.conj().T@R@V; D=V.conj().T@H@V
    return dict(incident=incident,outgoing=outgoing,admitted=incident-outgoing,
                environmental=env,receiver=receiver,transfer=W,environment_transfer=D,
                scattering=S,physical_admission=False)


def compare(base,candidate,a,omega,efficiency,incremental_cost_W):
    if not np.isfinite([efficiency,incremental_cost_W]).all() or not 0<=efficiency<=1 or incremental_cost_W<0:
        raise ValueError('cost or efficiency')
    b=solve(*base,a,omega); c=solve(*candidate,a,omega)
    gain=c['receiver']-b['receiver']; admission=c['admitted']-b['admitted']; loss=c['environmental']-b['environmental']
    return dict(baseline=b,candidate=c,admission_gain_W=admission,environment_loss_change_W=loss,
                receiver_gain_W=gain,incremental_diagnostic_W=efficiency*gain-incremental_cost_W,
                reverse_required_gain_W=None if efficiency==0 else incremental_cost_W/efficiency,
                decision='INDETERMINATE',physical_admission=False)



def leverage(base, a, omega, tangents, efficiency=1.):
    """Differentiate actual common-source scattering/receiver work.

    Tangents are derivatives of the SAME state_map(q) producing M,H,J,R,K,
    not independently selectable changes to the five operators. One
    adjoint per objective; fixed external incident history and frequency.
    Returns local power gradients, not a global nonlinear bound or
    physical reachability. Receiver efficiency held fixed.
    """
    if not np.isfinite(efficiency) or not 0<=efficiency<=1:
        raise ValueError("receiver efficiency")
    M,H,J,R,K=map(lambda x:np.asarray(x,complex),base)
    a=np.asarray(a,complex)
    z=solve(M,H,J,R,K,a,omega)
    A=H-J+1j*omega*M+R+K@K.conj().T
    X=2*np.linalg.solve(A,K@a); b=a-K.conj().T@X
    # dU=2 Re <R X,dX> + <X,dR X>.
    # dA_nat=2 Re <K b,dX> + 2 Re <b,dK* X>.
    zu=np.linalg.solve(A.conj().T,R@X)
    zn=np.linalg.solve(A.conj().T,K@b)
    useful=[];natural=[];loss=[]
    for tangent in tangents:
        dM,dH,dJ,dR,dK=map(lambda x:np.asarray(x,complex),tangent)
        if any(x.shape!=y.shape or not np.isfinite(x).all() for x,y in zip(
                (dM,dH,dJ,dR,dK),(M,H,J,R,K))):
            raise ValueError("common material tangent")
        if any(not np.allclose(x,x.conj().T) for x in (dM,dH,dR)) or not np.allclose(dJ,-dJ.conj().T):
            raise ValueError("energy tangent symmetry")
        dA=dH-dJ+1j*omega*dM+dR+dK@K.conj().T+K@dK.conj().T
        rhs=2*dK@a-dA@X
        receiver=float((2*np.vdot(zu,rhs)+np.vdot(X,dR@X)).real)
        admitted=float(2*(np.vdot(zn,rhs)+np.vdot(b,dK.conj().T@X)).real)
        useful.append(efficiency*receiver);natural.append(admitted);loss.append(admitted-receiver)
    return dict(useful_gradient=np.asarray(useful),admission_gradient=np.asarray(natural),
                environmental_gradient=np.asarray(loss),base=z,physical_admission=False,
                derivative_scope="LOCAL_FIXED_INCIDENCE_COMMON_STATE_TANGENTS")


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        n=4; m=3
        X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); M=X.conj().T@X+np.eye(n)
        H=np.eye(n); J=X-X.conj().T
        Y=rng.normal(size=(n,2))+1j*rng.normal(size=(n,2)); R=Y@Y.conj().T+np.eye(n)*.01
        K=rng.normal(size=(n,m))+1j*rng.normal(size=(n,m)); a=rng.normal(size=(m,2))+1j*rng.normal(size=(m,2))
        base=(M,H,J,R,K); candidate=(M,H*.7,J,R,K*1.4)
        w=rng.uniform(0,2); c=compare(base,candidate,a,w,.8,.1)
        for z in (c['baseline'],c['candidate']):
            err=abs(z['admitted']-z['environmental']-z['receiver']); worst=max(worst,err)
            assert err<1e-10; checks+=1
            S=z['scattering']; W=z['transfer']; D=z['environment_transfer']
            assert np.allclose(S.conj().T@S+W+D,np.eye(m)); checks+=1
            assert np.linalg.eigvalsh(W).max()<=1+1e-10; checks+=1
            assert np.isclose(z['receiver'],np.vdot(a,W@a).real); checks+=1
        assert np.isclose(c['receiver_gain_W'],c['admission_gain_W']-c['environment_loss_change_W']); checks+=1
    # Scalar critical coupling, conditional fixed receiver and detuning.
    for detuning in (0.,.1,1.,10.):
        h,r=.3,.7; k2=np.hypot(h+r,detuning)
        p=lambda g:4*g*r/((h+r+g)**2+detuning**2)
        assert p(k2)>=max(p(k2*.99),p(k2*1.01)); checks+=1
    base=tuple(np.array([[x]],complex) for x in (1.,.4,0.,.6,.8))
    tangent=tuple(np.array([[x]],complex) for x in (.1,.2,0.,-.1,.3))
    a=np.ones((1,1));w=.5;eps=1e-5
    q=leverage(base,a,w,[tangent],.7)
    b,c=[solve(*(tuple(x+sign*eps*y for x,y in zip(base,tangent))),a,w) for sign in (-1,1)]
    assert np.isclose(q["admission_gradient"][0],(c["admitted"]-b["admitted"])/(2*eps),rtol=1e-6);checks+=1
    assert np.isclose(q["useful_gradient"][0],.7*(c["receiver"]-b["receiver"])/(2*eps),rtol=1e-6);checks+=1
    print(f'{checks}/{checks} synthetic scattering controls PASS; max residual {worst:.3g}')

if __name__=='__main__': selftest()
