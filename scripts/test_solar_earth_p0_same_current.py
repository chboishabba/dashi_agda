"""Local conditional reference fixture (not physical geometry)."""
import numpy as np
from solar_earth_p0_same_current import advance
from solar_earth_p0_conservative_transport import kinetic

def fixture(rng):
    G=np.array([[-1,1,0],[0,-1,1],[1,0,-1]])
    n=3;m=1;k=3;ni=4+27+1;dim=ni+1
    M=np.eye(dim); H=np.zeros_like(M); J=H.copy(); R=H.copy(); P=np.zeros((dim,1)); P[-1,0]=.2
    C=np.ones((1,3)); J[:3,3:4]=C.T; J[3:4,:3]=-C
    mass=np.array([1.,2.,3.]); charge=np.array([-1.,1.,0.]); cv=np.array([1.,2.,3.]); formation=np.array([0.,4.,0.]); elements=np.array([[1,0,1],[0,1,1]])
    N=rng.uniform(10,20,(3,3)); slots=[]; heat=[]
    for i in range(3):
        pos=4+i*9; trace=rng.normal(size=(3,3))*.1; V=2.; sp=np.column_stack((N[i,:2]/V,charge[:2],mass[:2],[.1,.2])); cell=dict(cell_id=i,electric_trace=trace,volume_m3=V,species=sp,rho_neutral_kg_m3=N[i,2]*mass[2]/V)
        slots.append((pos,9,cell)); h=np.zeros_like(M)
        for j in range(3):
            sl=slice(pos+3*j,pos+3*j+3); M[sl,sl]=np.eye(3)*N[i,j]*mass[j]
            if j<2:
                coupling=N[i,j]*charge[j]*trace; J[sl,:n]=coupling; J[:n,sl]=-coupling.T
                neutral=slice(pos+6,pos+9); d=np.eye(3)*.1; h[sl,sl]+=d;h[neutral,neutral]+=d;h[sl,neutral]-=d;h[neutral,sl]-=d
        H+=h;heat.append(h)
    B=rng.normal(size=(3,1))*.1; T=np.array([[.2]]); L=np.array([[.1]]); ls=slice(31,32); R[:3,:3]=B@L@B.T;R[ls,ls]=1.;J[:3,ls]=-B@T;J[ls,:3]=T.T@B.T
    F=rng.normal(size=(3,1))*.1; J[:3,ni:]=F;J[ni:,:3]=-F.T;H[ni:,ni:]=.2
    model=dict(M=M,H=H,J=J,R=R,P=P,heat=heat,currents=slots,n=n,m=m,ni=ni,G=G,B=B,T=T,L=L,F=F,load_slice=ls,exterior_loss=np.array([[.2]]))
    x=rng.normal(size=dim)*.1; q=G.T@x[:3]; temp=rng.uniform(290,310,3); force=np.zeros(dim);a=rng.normal(size=1); S=np.array([[1],[1],[-1]]);extent=rng.uniform(0,.1,(3,1)); impulse=np.zeros((3,3,3));external=rng.uniform(0,.1,3)
    return model,x,q,a,force,.01,temp,mass,charge,cv,formation,elements,S,extent,impulse,external,np.full(3,.1),np.full(3,290.),np.full(3,.2),.8,N

def main():
    rng=np.random.default_rng(369); count=0; worst=0.
    for _ in range(64):
        args=fixture(rng); model,x,q,*_=args; N=args[-1]; z=advance(*args[:-1]); charge=args[8]; G=model['G']; flux=z['species_flux']; extent=args[13]; S=args[12]
        assert np.allclose(z['N'],N+G.T@flux+extent@S.T);count+=1
        assert np.allclose(z['charge_residual'],0,atol=1e-10);count+=1
        assert np.allclose(G.T@z['state'][:3],z['charge']);count+=1
        assert np.allclose(z['material_current'],-flux@charge/args[5]);count+=1
        assert np.all(z['N']>0);count+=1
        assert abs(z['remap_energy_residual'])<1e-9;count+=1
        assert abs(z['total_energy_residual'])<1e-9;count+=1
        assert all(np.allclose(c['species'][:,0]*c['volume_m3'],z['N'][i,:2]) for i,c in enumerate(z['cells']));count+=1
        stale=dict(model); stale['M']=model['M'].copy(); stale['M'][4,4]*=2
        try: advance(stale,*args[1:-1])
        except ValueError as err: assert 'stale material storage' in str(err); count+=1
        else: raise AssertionError('stale mass admitted')
        worst=max(worst,abs(z['total_energy_residual']))
    print(f'{count}/{count} reference fixture checks PASS, worst ledger residual {worst:.3g}')
if __name__=='__main__':main()
