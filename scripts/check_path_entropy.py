"""Nonlinear entropy reference on the same inertial geometry."""
import argparse,json
from pathlib import Path
import numpy as np
from check_path_inertial import graph,fixture
from solar_earth_p0_path_current import chart
from solar_earth_p0_path_inertial import advance
from solar_earth_p0_conservative_transport import kinetic
from solar_earth_p0_causal_vector import assemble
from solar_earth_p0_entropy import energy,gradient


def history(base,K,rows,lmax):
    S,D,J=base;n=S.shape[0];vertices,edges,ta,tb=graph();L,G,C0,C1=chart(rows,lmax,vertices,edges,n);C=np.r_[C0,C1] if K.shape[1]==len(C0)+len(C1) else C0
    nv=len(vertices);ne=len(edges);m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4;form=np.zeros(3);elements=np.array([[1,0,1],[0,1,1]]);vol=np.ones(nv);area=np.ones(ne);fields=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4);dt=1e-5
    c=np.array([1.5,1.5,1.5]);theta=np.full(3,1e-8);ref=np.full(3,10.);N=10+np.sin(np.arange(nv))[:,None]*np.ones((1,3));E=N*(.2*np.cos(np.arange(nv))[:,None]);P=np.zeros((nv,3,3));U=np.zeros(nv);x=np.zeros(n);other=np.zeros(K.shape[1]);checks=0
    def total():return .5*x@(S@x)+kinetic(N,P,m).sum()+energy(N,E,vol,c,theta,ref).sum()
    initial=total();entropy0=E.sum();loss=0.;prod=0.;records=[]
    for _ in range(8):
        args=(base,K,L,G,C,x,N,P,U,m,q,form,elements,vol,ta,tb,area,fields,nu,dt,other)
        r=advance(*args,entropy=(E,c,theta,ref));t=r['entropy_data'];es=max(abs(r[k]) for k in ('field_change','kinetic_change','thermal_change','loss','work','thermo_work'))
        assert abs(r['energy_error'])<1e-8*es+128*np.finfo(float).eps*initial;checks+=1
        assert r['gauss_error']<1e-8*np.linalg.norm(C@((r['N']-N)@q))+128*np.finfo(float).eps*np.linalg.norm(C)*np.linalg.norm(N)*np.linalg.norm(q);checks+=1
        assert abs(t['internal_increment']+t['work'])<1e-10*max(abs(t['work']),1e-30);checks+=1
        assert abs(t['entropy_advection_error'])<1e-12;checks+=1
        assert t['entropy_production']>=0 and np.all(t['internal_energy']>0);checks+=1
        assert abs(t['heat_payment_error'])<128*np.finfo(float).eps*initial;checks+=1
        assert np.all(r['N']>0) and not np.any(r['U']);checks+=1
        assert t['relative_fixed_point']<=1e-11;checks+=1
        records.append(dict(energy_error=abs(r['energy_error']),relative_energy=abs(r['energy_error'])/max(es,1e-300),gauss_error=r['gauss_error'],thermo_balance=abs(t['internal_increment']+t['work']),entropy_advection_error=abs(t['entropy_advection_error']),heat_payment_error=abs(t['heat_payment_error']),iterations=t['iterations'],relative_fixed_point=t['relative_fixed_point']))
        loss+=r['loss'];prod+=t['entropy_production'];x,N,P,U,other=[r[a] for a in ('state','N','P','U','other')];E=t['entropy']
    err=abs(total()-initial+loss)/initial;assert err<1e-10;checks+=1
    ent_err=abs(E.sum()-entropy0-prod);assert ent_err<1e-11 and prod>0;checks+=1
    assert np.linalg.norm(P)>0;checks+=1
    bad=list(args);bad[8]=np.ones(nv)
    try:advance(*bad,entropy=(E,c,theta,ref))
    except ValueError as exc:assert 'duplicate internal energy' in str(exc);checks+=1
    else:raise AssertionError('duplicate energy')
    return dict(lmax=lmax,field_states=n,weak_modes=K.shape[1],checks=checks,steps=8,history_relative_error=float(err),entropy_production=float(prod),entropy_balance_error=float(ent_err),**{k:float(max(a[k] for a in records)) for k in records[0]})


def main():
    p=argparse.ArgumentParser();p.add_argument('mapping',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args();rec=dict(scope='IDEAL_GAS_ENTROPY_REFERENCE_NOT_PHYSICAL_ADMISSION',rows=[],physical_admission=False)
    rng=np.random.default_rng(369);checks=0;worst=0.
    for _ in range(64):
        N=rng.uniform(1,10,(3,3));E=rng.normal(size=N.shape);V=np.ones(3);c=np.full(3,1.5);theta=np.full(3,1e-8);ref=np.ones(3);dn=N*rng.uniform(-.5,.5,N.shape);de=rng.normal(size=N.shape)
        mu,t,delta=gradient(N,E,V,c,theta,ref,dn,de);actual=energy(N+dn,E+de,V,c,theta,ref)-energy(N,E,V,c,theta,ref)
        err=np.linalg.norm(mu*dn+t*de-actual)/max(np.linalg.norm(actual),1e-300);assert err<1e-12;checks+=1;worst=max(worst,float(err))
        assert np.all(t>0);checks+=1
    rec.update(gradient_checks=checks,gradient_max_error=worst)
    def save():a.receipt.write_text(json.dumps(rec,indent=2)+'\n')
    for lmax in (1,2,3,5):
        rows,S,J,K=fixture(lmax);r=history((S,np.zeros_like(S),J),K,rows,lmax);rec['rows'].append(r);save();print(r,flush=True)
    with np.load(a.mapping) as data:
        rows=[{k:data[k][i] for k in ('xyz','U','Jhit','metric','weight','ds')} for i in range(len(data['status'])) if data['status'][i]=='return' and data['orientation'][i]<0 and data['flux_error'][i]<1e-5 and data['fd_error'][i]<1e-3]
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1);base,n,local,K=assemble(rows,table,3,1000.,material_cell=22);rec['global_reference']=history(base,K,local,3);rec['global_reference']['labels']=len(rows);save();print(rec['global_reference'],flush=True)
if __name__=='__main__':main()
