"""Inertial radial subcomplex and static-limit regression; reference inputs only."""
import json
import numpy as np
from scipy.sparse import csr_matrix
from check_path_current import fixture
from solar_earth_p0_path_current import chart
from solar_earth_p0_path_inertial import advance,velocity_trace
from solar_earth_p0_conservative_transport import kinetic


def graph():
    dirs=[]
    for lat,lon in ((20,0),(35,35),(45,80),(30,130),(25,190),(40,250),(32,310)):
        p,h=np.radians([lat,lon]);dirs.append(np.array([np.cos(p)*np.cos(h),np.cos(p)*np.sin(h),np.sin(p)]))
    vertices=[(t,x) for t in (0.,.4,1.) for x in dirs]
    edges=[(7*i+j,7*i+(j+1)%7) for i in range(3) for j in range(7)]+[(7*i+j,7*(i+1)+j) for i in range(2) for j in range(7)]
    tails=[];heads=[]
    for a,b in edges:
        ta,x=vertices[a];tb,y=vertices[b]
        if ta!=tb: tails.append(x);heads.append(y)
        else:
            d=x@y;s=np.sqrt(1-d*d);tails.append((y-d*x)/s);heads.append((d*y-x)/s)
    return vertices,edges,np.array(tails),np.array(heads)


def main():
    rng=np.random.default_rng(369);checks=0;results=[];vertices,edges,ta,tb=graph()
    for lmax in (1,2,3,5):
        rows,S,J,K=fixture(lmax);n=len(S);L,G,C0,C1=chart(rows,lmax,vertices,edges,n);C=np.r_[C0,C1];D=np.zeros_like(S)
        nv=len(vertices);ne=len(edges);k=3;N0=np.full((nv,k),10.);m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4;formation=np.zeros(k);elements=np.array([[1,0,1],[0,1,1]]);vol=np.ones(nv);area=np.ones(ne);fields=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4)
        for initial_velocity in (False,True):
            x=np.zeros(n);x[rows[lmax*(lmax+2)][2][0][0][0]]=1.;N=N0.copy();P=N[:,:,None]*m[None,:,None]*(rng.normal(size=(nv,k,3))*.01 if initial_velocity else np.zeros((nv,k,3)));U=np.full(nv,1e-8);other=np.zeros(K.shape[1]);dt=1e-5
            initial=.5*x@(S@x)+kinetic(N,P,m).sum()+U.sum();maxima={};totalheat=0.;totalwork=0.
            assert np.linalg.norm(K.T@(S@x)-C@(N@q))<1e-12;checks+=1
            for _ in range(8):
                r=advance((S,D,J),K,L,G,C,x,N,P,U,m,q,formation,elements,vol,ta,tb,area,fields,nu,dt,other)
                escale=max(abs(r['field_change']),abs(r['kinetic_change']),abs(r['thermal_change']),abs(r['work']),1e-300)
                gscale=max(np.linalg.norm(C@((r['N']-N)@q)),np.linalg.norm(K.T@(S@(r['state']-x))),1e-300)
                assert abs(r['energy_error'])<1e-8*escale+64*np.finfo(float).eps*initial;checks+=1
                assert r['gauss_error']<1e-8*gscale+64*np.finfo(float).eps*np.linalg.norm(C)*np.linalg.norm(N)*np.linalg.norm(q);checks+=1
                assert abs(r['work']-r['force_work'])<1e-12*max(abs(r['work']),1e-25);checks+=1
                assert abs(r['frozen_material_error'])<1e-8*escale+64*np.finfo(float).eps*initial;checks+=1
                assert r['drag_heat']>=0 and r['mixing_heat']>=-1e-18;checks+=1
                assert r['momentum_remap_error']<1e-14;checks+=1
                assert np.allclose(r['N'].sum(axis=0),N0.sum(axis=0),rtol=1e-13,atol=0);checks+=1
                assert np.all(r['N']>0) and np.linalg.norm(r['transfer'])>0;checks+=1
                for name,value in [('energy_abs',abs(r['energy_error'])),('energy_relative',abs(r['energy_error'])/escale),('gauss_abs',r['gauss_error']),('gauss_relative',r['gauss_error']/gscale),('force_work_abs',abs(r['work']-r['force_work'])),('current_abs',r['current_error']),('momentum_remap_abs',r['momentum_remap_error'])]:maxima[name]=max(maxima.get(name,0),float(value))
                totalheat+=r['drag_heat']+r['mixing_heat'];totalwork+=r['work'];x,N,P,U,other=[r[a] for a in ('state','N','P','U','other')]
            final=.5*x@(S@x)+kinetic(N,P,m).sum()+U.sum();assert abs(final-initial)<1e-12*initial;checks+=1
            results.append(dict(lmax=lmax,states=n+nv*k*3,weak_modes=K.shape[1],initial_velocity=initial_velocity,steps=8,history_relative_error=float(abs(final-initial)/initial),total_heat=totalheat,total_field_to_material_work=totalwork,relative_inventory_change=float(np.max(abs(N-N0))/10),**maxima))
        # Frozen-neutral, zero-B algebraic limit. Remove neutral columns;
        # static charged drag is invertible. The edge mobility is generally dense.
        W=velocity_trace(N0,vol,G,ta,tb,area).toarray();charged=np.array([3*(i*k+s)+c for i in range(nv) for s in range(2) for c in range(3)]);W=W[:,charged];drag=np.repeat((N0[:,:2]*m[:2]*nu).ravel(),3);M=np.repeat((N0[:,:2]*m[:2]).ravel(),3)
        R=(W/drag)@W.T;off=np.linalg.norm(R-np.diag(np.diag(R)))/np.linalg.norm(R);assert off>0;checks+=1
        u=rng.normal(size=ne*k);v=W.T@u/drag;assert np.allclose(W@v,R@u);checks+=1
        assert abs(u@R@u-np.sum(drag*v*v))<1e-12*max(1,abs(u@R@u));checks+=1
        assert np.linalg.eigvalsh(R).min()>-1e-10*np.linalg.norm(R);checks+=1
        errs=[]
        for omega in (1e3,1e2,1e1):
            Rw=(W/(drag+1j*omega*M))@W.T;errs.append(float(np.linalg.norm(Rw-R)/np.linalg.norm(R)))
        assert errs[2]<errs[1]<errs[0];checks+=1
        results[-1]['static_limit']={'off_diagonal_fraction':float(off),'relative_errors':errs,'omega':[1e3,1e2,1e1]}
    print(json.dumps(dict(scope='INERTIAL_RADIAL_SUBCOMPLEX_NOT_PHYSICAL_ADMISSION',checks=checks,histories=results,physical_admission=False),indent=2))
if __name__=='__main__':main()
