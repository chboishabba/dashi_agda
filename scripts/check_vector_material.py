"""Same-object conservative reassembly regression, manufactured material only."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.constants import elementary_charge,electron_mass,atomic_mass,Boltzmann
from scipy.sparse import csr_matrix
from solar_earth_p0_causal_vector import assemble,RE
from solar_earth_p0_integrated_trace import samples
from solar_earth_p0_igrf_mapping import field,coefficients
from solar_earth_p0_collision_pairs import collision_rates
from solar_earth_p0_vector_material import electric_trace,advance


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('profile',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args()
    inp=json.loads(a.input.read_text());coeff=inp['coeffs'] if isinstance(inp,dict) else inp;table=np.loadtxt(a.profile,delimiter=',',skiprows=1)
    rows=samples(coeff,3,12,24);base,n,local,grad=assemble(rows,table,3,1000.,material_cell=22);dim=base[0].shape[0]
    loc=np.array([[1.,1.,1.],[-1.,1.,1.]]);loc/=np.linalg.norm(loc,axis=1)[:,None];traces=[electric_trace(local,3,x,dim) for x in loc];g,h=coefficients(coeff);fields=np.array([field(x*(1+local[0][0]/RE),g,h)*1e-9 for x in loc]);V=np.full(2,1e8)
    m=np.array([electron_mass,16*atomic_mass-electron_mass,16*atomic_mass]);q=elementary_charge*np.array([-1.,1.,0.]);cv=np.full(3,1.5*Boltzmann);form=np.array([0.,13.6*elementary_charge,0.]);elements=np.array([[0,1,1],[1,0,1]]);stoich=np.array([[-1.],[-1.],[1.]])
    def rates(ns,T):return collision_rates([0.,0.,ns[-1]],T,T,T)[[0,3]]
    G=np.zeros((0,2));F=np.zeros((0,3));imp=np.zeros((2,3,3));ext=np.zeros(2);ports=csr_matrix((np.ones(2),([0,2*n],[0,1])),shape=(dim,2));load=csr_matrix((dim,dim));dt=.001
    # Both histories use the same manufactured initial state and natural excitation.
    N0=V[:,None]*np.array([[1e10,1e10,1e12],[2e10,2e10,2e12]]);T0=np.array([800.,900.]);x0=np.zeros(dim+18);x0[-18:]=np.array([20.,0,0,0,10,0,0,0,0]*2)
    out=[];checks=0;maxerr=0.
    for reaction in (False,True):
        N=N0.copy();T=T0.copy();x=x0.copy();total={k:0. for k in ('natural','background_loss','useful','drag_heat','storage','thermal','chemical')};start_nu=None
        for j in range(12):
            extent=(N[:,:1]*1e-4 if reaction else np.zeros((2,1)));incident=np.array([1.,0.]) if 3<=j<7 else np.zeros(2)
            r=advance(base,traces,V,fields,x,N,T,m,q,cv,form,elements,G,F,stoich,extent,imp,ext,rates,ports,incident,dt,load)
            if start_nu is None:start_nu=r['nu']
            assert abs(r['residual'])<1e-9 and abs(r['transport_residual'])<1e-9;checks+=2
            assert r['current_error']<1e-10 and r['drag_heat']>=0 and not r['weak_charge_checked'];checks+=3
            assert np.allclose(r['N']@q,N0@q,atol=1e-10) and np.allclose(r['N']@elements.T,N0@elements.T,rtol=1e-13);checks+=2
            assert np.all(r['T']>0) and np.all(r['nu_next']>0);checks+=2
            for k in total:total[k]+=r[k]
            maxerr=max(maxerr,abs(r['residual']));x,N,T=r['state'],r['N'],r['T']
        assert abs(total['natural']-total['background_loss']-total['useful']-total['storage'])<1e-9;checks+=1
        assert np.linalg.norm(r['nu_next']-start_nu)>0;checks+=1
        out.append(dict(reaction=reaction,temperature_start=T0.tolist(),temperature_end=T.tolist(),relative_count_change=float(np.max(abs(N-N0)/N0)),collision_start=start_nu.tolist(),collision_end=r['nu_next'].tolist(),**total))
    # A genuine compact radial gradient tests charge continuity, not just energy.
    # With no particle transfer, local charge-neutral reactions cannot pay this moment.
    from scipy.special import sph_harm_y
    from solar_earth_p0_integrated_trace import modes
    lift=[]
    for l,k in modes(3):
        Y=sph_harm_y(l,abs(k),np.arccos(loc[:,2]),np.arctan2(loc[:,1],loc[:,0]))
        Y=Y.real if k==0 else np.sqrt(2)*(Y.real if k>0 else Y.imag)
        lift.append(Y/(2*np.sqrt(l*(l+1))))
    lift=np.array(lift)
    assert np.linalg.norm((base[2]@grad).data)<1e-10;checks+=1
    r=advance(base,traces,V,fields,x0,N0,T0,m,q,cv,form,elements,G,F,stoich,np.zeros((2,1)),imp,ext,rates,ports,np.zeros(2),dt,load)
    mismatch=float(np.linalg.norm(dt*(grad.T@r["current"])))
    assert mismatch>1e-12;checks+=1
    try:advance(base,traces,V,fields,x0,N0,T0,m,q,cv,form,elements,G,F,stoich,np.zeros((2,1)),imp,ext,rates,ports,np.zeros(2),dt,load,weak=(grad,lift))
    except ValueError as e:assert "same-current weak charge mismatch" in str(e);checks+=1
    else:raise AssertionError("unpaid material continuity admitted")
    # Reject an invalid gradient rather than claim charge continuity on the spectral geometry.
    bad=csr_matrix((np.ones(1),([0],[0])),shape=(dim,1))
    try:advance(base,traces,V,fields,x0,N0,T0,m,q,cv,form,elements,G,F,stoich,np.zeros((2,1)),imp,ext,rates,ports,np.zeros(2),dt,load,weak=(bad,np.ones((1,2))))
    except ValueError as e:assert 'Maxwell gradient' in str(e);checks+=1
    else:raise AssertionError('invalid gradient admitted')
    rec=dict(scope='SAME_VECTOR_MATERIAL_REASSEMBLY_REFERENCE_NOT_PHYSICAL_ADMISSION',states=dim+18,labels=len(rows),radial_cell_altitude_m=local[0][0],checks=checks,max_step_residual=maxerr,histories=out,weak_charge_checked=False,weak_gradient_modes=grad.shape[1],unpaid_weak_charge_norm_C=mismatch,physical_admission=False)
    a.receipt.write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec),flush=True)
if __name__=='__main__':main()
