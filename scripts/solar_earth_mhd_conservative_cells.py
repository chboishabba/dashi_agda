"""Conservative ideal-MHD finite-volume work carrier, exact rational
diagnostic. Shared flux cancels on internal faces. No constrained transport,
entropy/Riemann convergence or actual solar-wind boundary supplied.
"""
import sympy as S
from solar_earth_mhd_boundary_work import face

def conservative(rho,v,p,B,mu,gamma):
    rho,p,mu,gamma=map(S.sympify,(rho,p,mu,gamma));v,B=map(S.Matrix,(v,B))
    if rho.is_positive is not True or p.is_nonnegative is not True or mu.is_positive is not True or (gamma-1).is_positive is not True or v.shape!=(3,1) or B.shape!=(3,1):raise ValueError('primitive chart')
    E=rho*v.dot(v)/2+p/(gamma-1)+B.dot(B)/(2*mu)
    return S.Matrix([rho,*list(rho*v),*list(B),E])

def primitive(U,mu,gamma):
    U=S.Matrix(U);mu,gamma=map(S.sympify,(mu,gamma))
    if U.shape!=(8,1) or U[0].is_positive is not True or mu.is_positive is not True or (gamma-1).is_positive is not True:raise ValueError('conservative chart')
    rho=U[0];v=U[1:4,0]/rho;B=U[4:7,0]
    p=S.simplify((gamma-1)*(U[7]-rho*v.dot(v)/2-B.dot(B)/(2*mu)))
    if p.is_nonnegative is not True:raise ValueError('negative pressure candidate')
    return rho,v,p,B

def normal_flux(U,n,mu,gamma):
    n=S.Matrix(n);rho,v,p,B=primitive(U,mu,gamma);mu=S.sympify(mu)
    r=face(rho,v,p,B,n,mu,gamma);vn=v.dot(n);bn=B.dot(n)
    momentum=rho*vn*v+(p+B.dot(B)/(2*mu))*n-bn*B/mu
    induction=vn*B-bn*v
    return S.Matrix([r['mass_flux'],*list(momentum),*list(induction),r['total_flux']])

def rusanov(U,V,n,mu,gamma,speed):
    """Supplied positive signal-speed bound is a premise; numerical
    flux only. No inference of entropy stability from positivity replay."""
    s=S.sympify(speed);U,V=map(S.Matrix,(U,V))
    if s.is_positive is not True:raise ValueError('signal bound')
    return (normal_flux(U,n,mu,gamma)+normal_flux(V,n,mu,gamma)-s*(V-U))/2

def step(states,volumes,internal,boundary,dt,mu,gamma):
    """One oriented shared numerical flux per internal face. Boundary
    exterior state is supplied. Check same total conservative balance and
    post-step positivity; divergence of reconstructed cell B not closed.
    No energy conversion to wave input inferred from face energy alone."""
    U=list(map(S.Matrix,states));V=list(map(S.sympify,volumes));h=S.sympify(dt);N=len(U)
    if N!=len(V) or not N or h.is_positive is not True or any(v.is_positive is not True for v in V):raise ValueError('volume chart')
    for u in U:primitive(u,mu,gamma)
    delta=[S.zeros(8,1) for _ in U];out=S.zeros(8,1);seen=set()
    for f in internal:
        key=f['id'];i,j=f['left'],f['right'];A=S.sympify(f['area'])
        if key in seen or not 0<=i<N or not 0<=j<N or i==j or A.is_positive is not True:raise ValueError('internal face')
        seen.add(key);F=h*A*rusanov(U[i],U[j],f['normal'],mu,gamma,f['speed'])
        delta[i]-=F;delta[j]+=F
    for f in boundary:
        key=f['id'];i=f['cell'];A=S.sympify(f['area'])
        if key in seen or not 0<=i<N or A.is_positive is not True:raise ValueError('outer face')
        seen.add(key);F=h*A*rusanov(U[i],f['exterior'],f['normal'],mu,gamma,f['speed'])
        delta[i]-=F;out+=F
    Y=[(u+d/v).applyfunc(S.simplify) for u,d,v in zip(U,delta,V)]
    for y in Y:primitive(y,mu,gamma)
    residual=(sum((v*(y-u) for v,y,u in zip(V,Y,U)),S.zeros(8,1))+out).applyfunc(S.simplify)
    assert residual==S.zeros(8,1)
    return dict(states=Y,outward_conservative=out,energy_outward=out[7],residual=residual,
                magnetic_constraint_admitted=False,physical_admission=False)

def fixture():
    R=S.Rational;u=conservative(1,[0,0,0],1,[0,0,1],1,2)
    v=conservative(2,[0,0,0],1,[0,0,1],1,2)
    assert primitive(u,1,2)[2]==1
    f=dict(id='shared',left=0,right=1,area=1,normal=[1,0,0],speed=2)
    r=step([u,v],[1,1],[f],[],R(1,10),1,2)
    assert r['states'][0][0]==R(11,10) and r['states'][1][0]==R(19,10)
    assert r['energy_outward']==0
    # Algebraic face balance fixture, not an actual closed 3D mesh.
    x=dict(id='left',cell=0,area=1,normal=[-1,0,0],speed=2,exterior=u)
    y=dict(id='right',cell=0,area=1,normal=[1,0,0],speed=2,exterior=u)
    assert step([u],[1],[],[x,y],R(1,10),1,2)['states']==[u]
    print('PASS conservative MHD shared-face and boundary balance controls',flush=True)
if __name__=='__main__':fixture()
