"""Closed homogeneous effective action branch, not an apparatus or original-source proof."""
import numpy as np
import sympy as s
from scipy.integrate import solve_ivp


def exact():
    H,J,k,K,V,e,ed,vd=s.symbols('H J k K V e ed vd',real=True)
    theta=H+2*J;rho=K+V+e;px=K-V-e;pt=K-V+e
    dh=k*(px+(rho-px-2*pt)/2)-theta*H
    dj=k*(pt+(rho-px-2*pt)/2)-theta*J
    drho=-2*theta*K-4*J*e
    C=2*H*J+J*J-k*rho
    assert s.expand(2*J*dh+2*(H+J)*dj-k*drho+2*theta*C)==0
    assert s.expand((dj-dh+theta*(J-H))/(2*k)-e)==0
    assert s.expand((rho+px)/2-K)==0
    assert s.expand((rho-pt)/2-V)==0
    X,p,z,dx,dp,dz=s.symbols('X p z dx dp dz',real=True)
    G=s.Matrix([[1,-X],[-X,1+X*X]])
    assert G.det()==1
    assert s.expand((s.Matrix([p,z]).T*G*s.Matrix([p,z]))[0]-(p-X*z)**2-z*z)==0
    # Exact coupling of the Maxwell flux and scalar energy, opposite signs.
    assert s.expand((-2*theta*K+e*vd)+(-4*J*e-e*vd)-drho)==0
    # At a fixed state the sign of flux is not observable through stress.
    Q,b=s.symbols('Q b',real=True,nonzero=True)
    E=Q**2*s.exp(-X)/(2*b**4)
    assert E.subs(Q,-Q)==E
    assert s.simplify(E.diff(X)+E)==0
    print('PASS constraint propagation, stress inverse, positive target metric, signed flux and exchange')


# q=(phi,Z,X,B,S,O,C); B and S are dynamic, no prescribed rest anchor.
# Potential is one declared example, not inferred from a measured device.
D=np.eye(7)
for i,j in ((2,3),(3,4),(5,6)):
    w=np.eye(7)[i]-np.eye(7)[j];D+=np.outer(w,w)


def target(q):
    G=np.eye(7);X=q[2];G[:2,:2]=[[1,-X],[-X,1+X*X]]
    return G


def decode(y,Q):
    a,b,H,J=y[:4];q=y[4:11];m=y[11:18]
    G=target(q);v=np.linalg.solve(G,m)
    K=v@m/2;V=q@D@q/2;e=Q*Q*np.exp(-q[2])/(2*b**4)
    return q,v,K,V,e


def rhs(t,y,Q):
    a,b,H,J=y[:4];q,v,K,V,e=decode(y,Q);m=y[11:18];theta=H+2*J
    # kappa=1; x-direction electric flux, transverse scale b.
    dh=V-e-theta*H;dj=V+e-theta*J
    force=-D@q;force[2]+=e-v[0]*v[1]+q[2]*v[1]**2
    return np.r_[a*H,b*J,dh,dj,v,force-theta*m,Q*a*np.exp(-q[2])/b**2]


def readout(y,Q):
    H,J=y[2:4];q,v,K,V,e=decode(y,Q);rho=K+V+e
    d=rhs(0,y,Q);dh,dj=d[2:4];theta=H+2*J
    # R_(0i0i) in the parallel comoving orthonormal frame.
    rx,rt=-dh-H*H,-dj-J*J
    # Reverse from expansion plus tidal readout; curvature alone insufficient.
    dh2,dj2=-rx-H*H,-rt-J*J
    rho2=2*H*J+J*J;ee=(dj2-dh2+theta*(J-H))/2
    px=dh2+theta*H;pt=dj2+theta*J
    VV=(px+pt)/2;KK=rho2-VV-ee
    return np.array([rho, K,V,e]),np.array([rho2,KK,VV,ee]),np.array([rx,rt])


def run():
    exact();q=np.array([.1,-.2,.3,.2,-.1,.2,-.3]);m=np.array([.2,.1,-.1,.02,.04,.05,-.08])
    Q=.4;J=.6;y=np.r_[1.,1.,0.,J,q,m,0.]
    _,_,K,V,e=decode(y,Q);y[2]=(K+V+e-J*J)/(2*J)
    T=.15
    f=lambda t,x:rhs(t,x,Q)
    sol=solve_ivp(f,(0,T),y,rtol=1e-11,atol=1e-13,dense_output=True)
    assert sol.success
    worst=0.
    for t in np.linspace(0,T,21):
        x=sol.sol(t);p,r,_=readout(x,Q);worst=max(worst,np.max(abs(p-r)))
        assert np.min(x[:2])>0
    assert worst<1e-10
    end=sol.y[:,-1];back=solve_ivp(f,(T,0),end,rtol=1e-11,atol=1e-13)
    assert back.success and np.max(abs(back.y[:,-1]-y))<1e-10
    neg=solve_ivp(lambda t,x:rhs(t,x,-Q),(0,T),y,rtol=1e-11,atol=1e-13)
    assert neg.success
    np.testing.assert_allclose(neg.y[:-1,-1],end[:-1],atol=1e-11,rtol=1e-10)
    np.testing.assert_allclose(neg.y[-1,-1],-end[-1],atol=1e-11,rtol=1e-10)
    print('PASS numerical coarse forward/reverse and 21 same-state receiver inverses; max discrepancy <1e-10')
    print('PASS opposite signed flux, identical metric/stress, opposite gauge potential change')
    print('OPEN actual material/Earth/KK/string/TOV/F8 source attachments and all physical acceptance')

if __name__=='__main__':run()
