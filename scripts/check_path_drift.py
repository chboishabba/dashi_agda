"""Same-state passive drift reference on radial and retained IGRF geometry."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from scipy.constants import elementary_charge
from solar_earth_p0_path_current import chart
from solar_earth_p0_path_drift import advance
from solar_earth_p0_causal_vector import assemble
from check_path_current import fixture


def graph():
    dirs=[]
    for lat,lon in ((20,0),(35,35),(45,80),(30,130),(25,190),(40,250),(32,310)):
        p,h=np.radians([lat,lon]);dirs.append(np.array([np.cos(p)*np.cos(h),np.cos(p)*np.sin(h),np.sin(p)]))
    vertices=[(t,x) for t in (0.,.4,1.) for x in dirs]
    edges=[(7*i+j,7*i+(j+1)%7) for i in range(3) for j in range(7)]+[(7*i+j,7*(i+1)+j) for i in range(2) for j in range(7)]
    return vertices,edges


def history(base,K,rows,lmax,si,steps=8):
    S,D,J=map(csr_matrix,base);K=csr_matrix(K);n=S.shape[0];vertices,edges=graph();L,G,C0,C1=chart(rows,lmax,vertices,edges,n);C=np.r_[C0,C1] if K.shape[1]==len(C0)+len(C1) else C0
    # Fixed initial field in the selected toroidal basis. No driver or source.
    x=np.zeros(n);idx=rows[lmax*(lmax+2)][2][0][0][0];x[idx]=1.
    # Verify the selected compact initial Gauss moments, not all Gauss moments.
    assert np.linalg.norm(K.T@(S@x))<1e-14
    q=np.array([-1.,1.,0.])*(elementary_charge if si else 1.);count=1e10 if si else 10.;N=np.full((len(vertices),3),count);U=np.full(len(vertices),1e-8 if si else 1.);other=np.zeros(K.shape[1]);m=np.array([1.,2.,3.])*(1e-27 if si else 1.);form=np.zeros(3);elements=np.array([[1,0,1],[0,1,1]])
    dt=.001 if si else 1e-6;initial=.5*(x@(S@x));N0=N.copy();U0=U.copy();initial_x=x.copy();out=[]
    for i in range(steps):
        # Manufactured passive number mobility, rebuilt from current endpoint counts.
        # No claim of physical collisional mobility or pressure closure.
        ma=np.minimum(N[np.argmin(G,axis=1)],N[np.argmax(G,axis=1)])/count*(1e29 if si else 1e-3)
        ma[:,2]=0.
        r=advance((S,D,J),K,L,G,C,x,N,U,m,q,form,elements,ma,dt,other)
        scale=max(abs(r['field_change']),abs(r['loss']),abs(r['material_change']),abs(r['heat']),1e-300)
        es=abs(r['energy_error'])/scale
        gs=r['gauss_error']/max(np.linalg.norm(C@((r['N']-N)@q)),np.linalg.norm(K.T@(S@(r['state']-x))),np.linalg.norm(r['other']-other),1e-300)
        # Mixed tolerances: inventory/thermal differences can be much smaller
        # than the floating point endpoint stores. This is a diagnostic, not
        # an interval roundoff certificate. Retain raw relative errors.
        e_floor=64*np.finfo(float).eps*(np.sum(abs(U))+initial)
        g_floor=64*np.finfo(float).eps*np.linalg.norm(C)*np.linalg.norm(N)*np.linalg.norm(q)
        assert abs(r['energy_error'])<1e-8*scale+e_floor,(es,r['energy_error'],scale)
        assert r['gauss_error']<1e-8*np.linalg.norm(C@((r['N']-N)@q))+g_floor,(gs,r['gauss_error'])
        assert r['heat']>=0 and abs(r['heat']-r['field_work'])<1e-10*max(r['heat'],1e-300)
        assert r['current_error']<1e-10*max(np.linalg.norm(L@(r['transfer']@q)/dt),1e-300)
        assert np.allclose(r['N'].sum(0),N0.sum(0),rtol=1e-13,atol=0)
        assert np.all(r['N']>0)
        assert np.linalg.norm(r['transfer'])>0
        out.append(dict(step=i,relative_energy_error=float(es),relative_gauss_error=float(gs),**{k:r[k] for k in ('field_work','heat','loss','field_change','material_change','energy_error','gauss_error','current_error','charge_error')}))
        x,N,U,other=r['state'],r['N'],r['U'],r['other']
    final=.5*(x@(S@x));history_error=abs(final-initial+sum(a['loss'] for a in out)+(U-U0).sum())/max(initial,1e-300)
    assert history_error<1e-6+64*np.finfo(float).eps*steps*np.sum(abs(U0))/initial
    assert final<=initial*(1+1e-10)
    # Invalid negative mobility and donor-exhaustion controls.
    args=((S,D,J),K,L,G,C,initial_x,N0,U0,m,q,form,elements)
    for bad,reason in ((-ma,'positive material'),):
        try:advance(*args,bad,dt,np.zeros(K.shape[1]))
        except ValueError as exc:assert reason in str(exc)
        else:raise AssertionError('invalid mobility')
    depleted=list(args);depleted[6]=N0*1e-14
    try:advance(*depleted,ma,dt,np.zeros(K.shape[1]))
    except ValueError as exc:assert 'donor exhausted' in str(exc)
    else:raise AssertionError('unpaid transfer admitted')
    return dict(lmax=lmax,states=n,weak_modes=K.shape[1],steps=out,initial_field_energy=float(initial),final_field_energy=float(final),history_relative_energy_error=float(history_error),relative_inventory_change=float(np.max(abs(N-N0))/count),max_step_energy_error=max(a['relative_energy_error'] for a in out),max_step_gauss_error=max(a['relative_gauss_error'] for a in out))


def main():
    p=argparse.ArgumentParser();p.add_argument('mapping',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args();rec=dict(scope='PASSIVE_PATH_DRIFT_NOT_PHYSICAL_ADMISSION',local=[],global_reference=None,physical_admission=False)
    for lmax in (1,2,3,5):
        rows,S,J,K=fixture(lmax);r=history((S,np.zeros_like(S),J),K,rows,lmax,False);rec['local'].append(r);a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print('local',lmax,r['max_step_energy_error'],r['max_step_gauss_error'],flush=True)
    with np.load(a.mapping) as data:
        rows=[{k:data[k][i] for k in ('xyz','U','Jhit','metric','weight','ds')} for i in range(len(data['status'])) if data['status'][i]=='return' and data['orientation'][i]<0 and data['flux_error'][i]<1e-5 and data['fd_error'][i]<1e-3]
    table=np.loadtxt(a.profile,delimiter=',',skiprows=1);base,n,local,K=assemble(rows,table,3,1000.,material_cell=22);r=history(base,K,local,3,True);r['labels']=len(rows);rec['global_reference']=r;a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print('global',r['states'],r['max_step_energy_error'],r['max_step_gauss_error'],flush=True)
if __name__=='__main__':main()
