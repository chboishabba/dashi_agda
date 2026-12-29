"""Cold, frozen-composition multifluid material in physical SI coordinates.
A causal local material realization, not full compressible/chemical MHD.
No physical actuation parameters, source calibration or receiver admission.
"""
import numpy as np


def cross(b):
    x,y,z=b
    return np.array([[0.,-z,y],[z,0.,-x],[-y,x,0.]])


def species_data(B,sp):
    B,sp=np.asarray(B,float),np.asarray(sp,float)
    if B.shape!=(3,) or sp.ndim!=2 or sp.shape[1]!=4 or not len(sp) or not np.isfinite(B).all() or not np.isfinite(sp).all():
        raise ValueError('species geometry')
    if np.any(sp[:,0]<=0) or np.any(sp[:,1]==0) or np.any(sp[:,2:]<=0):
        raise ValueError('positive density, mass and collision required')
    return B,sp


def conductivity(B,sp,omega):
    B,sp=species_data(B,sp)
    if not np.isfinite(omega): raise ValueError('frequency')
    return sum(n*q*q/m*np.linalg.inv((nu+1j*omega)*np.eye(3)+q/m*cross(B)) for n,q,m,nu in sp)


def collision_unknown_cap(B,sp,omega):
    # Density, charge and mass known, collision rate not used. The
    # perpendicular circular eigenvalues are shifted by signed gyrofrequency.
    # A resonance or DC parallel direction requires an actual damping bound.
    B,sp=species_data(B,sp)
    if not np.isfinite(omega): raise ValueError('frequency')
    out=0.
    for n,q,m,_ in sp:
        gyro=q*np.linalg.norm(B)/m
        d=min(abs(omega),abs(omega-gyro),abs(omega+gyro))
        if d==0: return np.inf
        out+=n*q*q/(m*d)
    return out


def cell(Me,Je,P,B,sp,rho_neutral,volume):
    # Coordinates: EM effort, laboratory charged-species velocities, neutral
    # velocity. All velocities share a spatial frame. Background B is fixed.
    B,sp=species_data(B,sp)
    Me,Je,P=map(lambda x:np.asarray(x,float),(Me,Je,P)); n=len(Me)
    if Me.shape!=(n,n) or Je.shape!=(n,n) or P.shape!=(3,n) or not all(np.isfinite(a).all() for a in (Me,Je,P)) or not np.isfinite([rho_neutral,volume]).all() or min(rho_neutral,volume)<=0:
        raise ValueError('cell geometry')
    if not np.allclose(Me,Me.T) or np.linalg.eigvalsh(Me).min()<=0 or not np.allclose(Je,-Je.T):
        raise ValueError('storage or exchange')
    dim=n+3*(len(sp)+1); M=np.zeros((dim,dim)); H=M.copy(); J=M.copy()
    M[:n,:n]=Me; J[:n,:n]=Je
    neutral=slice(dim-3,dim); M[neutral,neutral]=volume*rho_neutral*np.eye(3)
    for j,(ns,q,m,nu) in enumerate(sp):
        s=slice(n+3*j,n+3*j+3); mass=volume*ns*m; coupling=volume*ns*q*P
        M[s,s]=mass*np.eye(3); J[s,:n]=coupling; J[:n,s]=-coupling.T
        J[s,s]=-volume*ns*q*cross(B)
        D=mass*nu*np.eye(3)
        H[s,s]+=D; H[neutral,neutral]+=D; H[s,neutral]-=D; H[neutral,s]-=D
    return M,H,J



def density_pencil_directional(B,N,dN,mass,charge,nu):
    """Exact density directional matrices of the original local cell's
    velocity block (M,H,J), with fixed B, collision rates and volume.
    N are particle counts per finite material cell; dN may be signed.
    Charged species precede the final neutral species. No EOS derivative.
    """
    B,N,dN,mass,charge,nu=map(lambda x:np.asarray(x,float),
                               (B,N,dN,mass,charge,nu))
    k=len(N)
    if B.shape!=(3,) or dN.shape!=N.shape or mass.shape!=N.shape or charge.shape!=N.shape or nu.shape!=(k-1,) or k<2 or charge[-1]!=0 or np.any(charge[:-1]==0) or np.any(mass<=0) or np.any(N<=0) or np.any(nu<=0):
        raise ValueError("material density tangent support")
    if not all(np.isfinite(x).all() for x in (B,N,dN,mass,charge,nu)):
        raise ValueError("nonfinite tangent")
    dim=3*k;M=np.zeros((dim,dim));H=M.copy();J=M.copy()
    neutral=slice(dim-3,dim)
    M[neutral,neutral]=dN[-1]*mass[-1]*np.eye(3)
    for species in range(k-1):
        sl=slice(3*species,3*species+3)
        dm=dN[species]*mass[species]
        M[sl,sl]=dm*np.eye(3)
        J[sl,sl]=-dN[species]*charge[species]*cross(B)
        drag=dm*nu[species]*np.eye(3)
        H[sl,sl]+=drag;H[neutral,neutral]+=drag
        H[sl,neutral]-=drag;H[neutral,sl]-=drag
    return M,H,J

def midpoint(M,H,J,x,force,dt):
    A=J-H
    y=np.linalg.solve(M-dt*A/2,(M+dt*A/2)@x+dt*force)
    v=(x+y)/2
    return y,dt*v@force,dt*v@H@v


def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        B=rng.normal(size=3); sp=np.array([[2.,-1.,.2,.5],[2.,1.,2.,.7]])
        P=rng.normal(size=(3,3)); X=rng.normal(size=(3,3)); Me=X.T@X+np.eye(3); Je=X-X.T
        M,H,J=cell(Me,Je,P,B,sp,3.,2.)
        assert np.allclose(J,-J.T); checks+=1
        assert np.linalg.eigvalsh(M).min()>0; checks+=1
        assert np.linalg.eigvalsh(H).min()>-1e-10; checks+=1
        x=rng.normal(size=len(M)); f=rng.normal(size=len(M)); dt=.05
        v=x[3:].reshape(-1,3); heat=sum(2*n*m*nu*np.linalg.norm(v[j]-v[-1])**2 for j,(n,q,m,nu) in enumerate(sp))
        assert np.isclose(x@H@x,heat); checks+=1
        # Collision forces are equal and opposite across all species.
        assert np.linalg.norm((H@x)[3:].reshape(-1,3).sum(axis=0))<1e-10; checks+=1
        y,w,d=midpoint(M,H,J,x,f,dt); err=abs((y@M@y-x@M@x)/2-w+d); worst=max(worst,err)
        assert err<1e-10; checks+=1
        omega=rng.uniform(.1,10.); S=conductivity(B,sp,omega); E=rng.normal(size=3)+1j*rng.normal(size=3)
        vel=[np.linalg.solve((nu+1j*omega)*np.eye(3)+q/m*cross(B),q/m*E) for n,q,m,nu in sp]
        assert np.allclose(S@E,sum(n*q*v for (n,q,m,nu),v in zip(sp,vel))); checks+=1
        assert np.isclose(np.vdot(E,S@E).real,sum(n*m*nu*np.vdot(v,v).real for (n,q,m,nu),v in zip(sp,vel))); checks+=1
        assert np.linalg.norm(S,2)<=collision_unknown_cap(B,sp,omega)+1e-10; checks+=1
        assert np.isinf(collision_unknown_cap(B,sp,0.)); checks+=1
        # Frozen neutral and EM effort: eliminate species velocities from
        # the same dynamical operator, not an independent fitted tensor.
        sl=slice(3,9); Q=H-J+1j*omega*M
        adm=Q[:3,sl]@np.linalg.solve(Q[sl,sl],-Q[sl,:3])
        assert np.allclose(adm,2*P.T@S@P); checks+=1
    print(f'{checks}/{checks} causal multifluid checks PASS; max energy residual {worst:.3g}')


if __name__=='__main__': selftest()
