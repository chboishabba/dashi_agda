"""Restricted O/N2/O2 neutral collision closure, SI; no event calibration.
Ieda (2020), doi:10.1029/2019JA027128, Table B1 and A1-A2;
Schunk-Nagy electron terms as reproduced in doi:10.1186/s40645-021-00417-8 Eq.10.
No GUISDAP numerical floor or effective CO used as a physical collision rate.
"""
import numpy as np

# rows NO+, O2+, O+; columns N2, O2, O, in m^3/s
BASE = 1e-16*np.array([[4.36,4.28,2.45],[4.15,4.08,2.32],[6.85,6.66,4.01]])

def coefficients(Te,Ti,Tn):
    if not np.isfinite([Te,Ti,Tn]).all() or not 0<Te<1/1.21e-4 or min(Ti,Tn)<=0:
        raise ValueError('temperature outside nonnegative coefficient domain')
    tr=(Ti+Tn)/2
    c=BASE.copy()
    c[1,1]=max(c[1,1],2.62e-17*np.sqrt(tr)*(1-.074*np.log10(tr))**2)
    c[2,2]=max(c[2,2],3.68e-17*np.sqrt(tr)*(1-.065*np.log10(tr))**2)
    e=np.array([2.33e-17*(1-1.21e-4*Te)*Te,
                1.82e-16*(1+.036*np.sqrt(Te))*np.sqrt(Te),
                8.90e-17*(1+5.7e-4*Te)*np.sqrt(Te)])
    return np.vstack([e,c])

def collision_rates(neutrals,Te,Ti,Tn):
    n=np.asarray(neutrals,float)
    if n.shape!=(3,) or not np.isfinite(n).all() or np.any(n<0):
        raise ValueError('neutral density support')
    return coefficients(Te,Ti,Tn)@n

def composition_fibre(ne,atomic_fraction,molecular_o2_fraction):
    if not np.isfinite([ne,atomic_fraction,molecular_o2_fraction]).all() or ne<=0 or not 0<=atomic_fraction<=1 or not 0<=molecular_o2_fraction<=1:
        raise ValueError('composition')
    mol=ne*(1-atomic_fraction)
    return np.array([ne,mol*(1-molecular_o2_fraction),mol*molecular_o2_fraction,ne*atomic_fraction])

def selftest():
    rng=np.random.default_rng(369); count=0
    for _ in range(64):
        Te,Ti,Tn=rng.uniform(200,3000,3); n=10**rng.uniform(9,19,3)
        c=coefficients(Te,Ti,Tn); v=collision_rates(n,Te,Ti,Tn)
        assert np.all(c>=0); count+=1
        assert np.all(c[1:]>=BASE); count+=1
        assert np.allclose(collision_rates(2*n,Te,Ti,Tn),2*v); count+=1
        assert np.allclose(v,sum(c[:,i]*n[i] for i in range(3))); count+=1
        assert np.array_equal(collision_rates(np.zeros(3),Te,Ti,Tn),np.zeros(4)); count+=1
        ne=10**rng.uniform(9,12); a,f=rng.uniform(0,1,2); d=composition_fibre(ne,a,f)
        assert np.isclose(d[1:].sum(),d[0]); count+=1
        assert np.all(d>=0); count+=1
    print(f'{count}/{count} synthetic collision/composition controls PASS')

if __name__=='__main__': selftest()
