"""Quadratic density store, same-current inertial closure; manufactured only."""
import argparse,json
from pathlib import Path
import numpy as np
from check_path_inertial import graph,fixture
from solar_earth_p0_path_current import chart
from solar_earth_p0_path_inertial import advance
from solar_earth_p0_conservative_transport import kinetic
from solar_earth_p0_causal_vector import assemble


def history(base,K,rows,lmax):
    S,D,J=base;n=S.shape[0];vertices,edges,ta,tb=graph();L,G,C0,C1=chart(rows,lmax,vertices,edges,n);C=np.r_[C0,C1] if K.shape[1]==len(C0)+len(C1) else C0
    nv=len(vertices);ne=len(edges);m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4;form=np.zeros(3);elements=np.array([[1,0,1],[0,1,1]]);vol=np.ones(nv);area=np.ones(ne);fields=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4);dt=1e-5
    ref=np.full((nv,3),10.);alpha=np.full_like(ref,1e-8);N0=ref+np.sin(np.arange(nv))[:,None]*.1;U0=np.full(nv,1e-8);out=[]
    for pressure in (False,True):
        N=N0.copy();P=np.zeros((nv,3,3));U=U0.copy();x=np.zeros(n);other=np.zeros(K.shape[1]);pot=(ref,alpha) if pressure else None
        def energy(x,N,P,U):return .5*x@(S@x)+kinetic(N,P,m).sum()+U.sum()+(.5*np.sum(alpha*(N-ref)**2) if pressure else 0.)
        initial=energy(x,N,P,U);loss=0.;checks=0;mx={};works=[]
        for _ in range(8):
            r=advance(base,K,L,G,C,x,N,P,U,m,q,form,elements,vol,ta,tb,area,fields,nu,dt,other,potential=pot)
            es=max(abs(r[k]) for k in ('field_change','kinetic_change','thermal_change','compression_change','loss','work','thermo_work'))
            assert abs(r['energy_error'])<1e-8*es+128*np.finfo(float).eps*initial;checks+=1
            assert r['gauss_error']<1e-8*np.linalg.norm(C@((r['N']-N)@q))+128*np.finfo(float).eps*np.linalg.norm(C)*np.linalg.norm(N)*np.linalg.norm(q);checks+=1
            assert abs(r['compression_change']+r['thermo_work'])<1e-8*es+128*np.finfo(float).eps*initial;checks+=1
            assert r['density_error']<1e-15;checks+=1
            assert np.allclose(r['N'].sum(0),N0.sum(0),rtol=1e-13) and np.all(r['N']>0);checks+=1
            assert abs(r['frozen_material_error'])<1e-8*es+128*np.finfo(float).eps*initial;checks+=1
            assert r['drag_heat']>=0 and r['mixing_heat']>=-1e-18;checks+=1
            for k in ('energy_error','gauss_error','density_error'):mx[k]=max(mx.get(k,0),abs(r[k]))
            mx['relative_energy']=max(mx.get('relative_energy',0),abs(r['energy_error'])/max(es,1e-300));mx['thermo_balance']=max(mx.get('thermo_balance',0),abs(r['compression_change']+r['thermo_work']))
            works.append(r['thermo_work']);loss+=r['loss'];x,N,P,U,other=[r[k] for k in ('state','N','P','U','other')]
        err=abs(energy(x,N,P,U)-initial+loss)/initial;assert err<1e-10;checks+=1
        if pressure:assert np.linalg.norm(P)>0 and sum(works)>0;checks+=1
        else:assert not np.any(P) and not np.any(x) and np.array_equal(N,N0);checks+=1
        out.append(dict(pressure=pressure,checks=checks,steps=8,history_relative_error=float(err),thermo_work=sum(works),inventory_change=float(np.linalg.norm(N-N0)),**mx))
    try:advance(base,K,L,G,C,x,N,P,U,m,q,form,elements,vol,ta,tb,area,fields,nu,dt,other,potential=(ref,-alpha))
    except ValueError as exc:assert 'positive density potential' in str(exc)
    else:raise AssertionError('negative stiffness admitted')
    return dict(lmax=lmax,field_states=n,weak_modes=K.shape[1],histories=out,negative_stiffness_rejected=True)


def main():
    p=argparse.ArgumentParser();p.add_argument('mapping',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args();rec=dict(scope='QUADRATIC_DENSITY_ENERGY_NOT_PHYSICAL_EOS',rows=[],physical_admission=False)
    def save():a.receipt.write_text(json.dumps(rec,indent=2)+'\n')
    for lmax in (1,2,3,5):
        rows,S,J,K=fixture(lmax);rec['rows'].append(history((S,np.zeros_like(S),J),K,rows,lmax));save();print(lmax,rec['rows'][-1],flush=True)
    with np.load(a.mapping) as data:
        rows=[{k:data[k][i] for k in ('xyz','U','Jhit','metric','weight','ds')} for i in range(len(data['status'])) if data['status'][i]=='return' and data['orientation'][i]<0 and data['flux_error'][i]<1e-5 and data['fd_error'][i]<1e-3]
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1);base,n,local,K=assemble(rows,table,3,1000.,material_cell=22);rec['global_reference']=history(base,K,local,3);rec['global_reference']['labels']=len(rows);save();print('global',rec['global_reference'],flush=True)
if __name__=='__main__':main()
