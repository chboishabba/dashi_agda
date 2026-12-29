"""Same-state inertial closure on cached reference assembly, not physical admission."""
import argparse,json
from pathlib import Path
import numpy as np
from check_path_inertial import graph
from solar_earth_p0_causal_vector import assemble
from solar_earth_p0_path_current import chart
from solar_earth_p0_path_inertial import advance
from solar_earth_p0_conservative_transport import kinetic


def main():
    p=argparse.ArgumentParser()
    for name in ('mapping','profile','receipt'):p.add_argument(name,type=Path)
    a=p.parse_args()
    with np.load(a.mapping) as data:
        rows=[{k:data[k][i] for k in ('xyz','U','Jhit','metric','weight','ds')} for i in range(len(data['status'])) if data['status'][i]=='return' and data['orientation'][i]<0 and data['flux_error'][i]<1e-5 and data['fd_error'][i]<1e-3]
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1);base,n,local,K=assemble(rows,table,3,1000.,material_cell=22);S,D,J=base;dim=S.shape[0];vertices,edges,ta,tb=graph();L,G,C,_=chart(local,3,vertices,edges,dim)
    nv=len(vertices);ne=len(edges);N0=np.full((nv,3),10.);m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4;form=np.zeros(3);elements=np.array([[1,0,1],[0,1,1]]);vol=np.ones(nv);area=np.ones(ne);fields=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4)
    rec=dict(scope='CACHED_IGRF_REFERENCE_INERTIAL_NOT_PHYSICAL_ADMISSION',labels=len(rows),states=dim+nv*9,weak_modes=K.shape[1],histories=[],physical_admission=False);rng=np.random.default_rng(369)
    for moving in (False,True):
        x=np.zeros(dim);x[local[15][2][0][0][0]]=1.;N=N0.copy();P=N[:,:,None]*m[None,:,None]*(rng.normal(size=(nv,3,3))*.01 if moving else np.zeros((nv,3,3)));U=np.full(nv,1e-8);other=np.zeros(K.shape[1]);dt=1e-5
        initial=.5*x@(S@x)+kinetic(N,P,m).sum()+U.sum();out=[]
        assert np.linalg.norm(K.T@(S@x)-C@(N@q))<1e-12
        for i in range(8):
            r=advance(base,K,L,G,C,x,N,P,U,m,q,form,elements,vol,ta,tb,area,fields,nu,dt,other)
            es=max(abs(r['field_change']),abs(r['kinetic_change']),abs(r['thermal_change']),abs(r['work']),abs(r['loss']),1e-300);gs=max(np.linalg.norm(C@((r['N']-N)@q)),np.linalg.norm(K.T@(S@(r['state']-x))),np.linalg.norm(r['other']-other),1e-300)
            assert abs(r['energy_error'])<1e-8*es+64*np.finfo(float).eps*initial
            assert r['gauss_error']<1e-8*gs+64*np.finfo(float).eps*np.linalg.norm(C)*np.linalg.norm(N)*np.linalg.norm(q)
            assert abs(r['work']-r['force_work'])<1e-12*max(abs(r['work']),1e-25)
            assert r['drag_heat']>=0 and r['mixing_heat']>=-1e-18 and r['momentum_remap_error']<1e-14
            assert np.allclose(r['N'].sum(0),N0.sum(0),rtol=1e-13,atol=0) and np.all(r['N']>0)
            out.append(dict(relative_energy=float(abs(r['energy_error'])/es),relative_gauss=float(r['gauss_error']/gs),**{k:r[k] for k in ('energy_error','gauss_error','loss','work','force_work','drag_heat','mixing_heat','current_error','momentum_remap_error')}))
            x,N,P,U,other=[r[k] for k in ('state','N','P','U','other')]
        final=.5*x@(S@x)+kinetic(N,P,m).sum()+U.sum();err=abs(final-initial+sum(t['loss'] for t in out))/initial;assert err<1e-10
        rec['histories'].append(dict(initial_velocity=moving,steps=len(out),history_relative_error=float(err),max_relative_energy=max(t['relative_energy'] for t in out),max_relative_gauss=max(t['relative_gauss'] for t in out),max_energy_abs=max(abs(t['energy_error']) for t in out),max_gauss_abs=max(t['gauss_error'] for t in out),rows=out));a.receipt.write_text(json.dumps(rec,indent=2)+'\n')
        print(json.dumps({k:v for k,v in rec['histories'][-1].items() if k!='rows'}),flush=True)
if __name__=='__main__':main()
