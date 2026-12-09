"""Conditional fixed-frequency reverse target acceptance."""
import numpy as np
from solar_earth_p0_receiver_geometry import reverse_target
from solar_earth_p0_terminal import terminal


def main():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        X=rng.normal(size=(5,5))+1j*rng.normal(size=(5,5))
        A=X.conj().T@X+np.eye(5)+X-X.conj().T
        B=rng.normal(size=(5,3)); B=np.column_stack((B,B[:,0]))
        F=rng.normal(size=(5,2))+1j*rng.normal(size=(5,2))
        Q,_,_=np.linalg.svd(B,full_matrices=False); Q=Q[:,:3]
        _,_,R,I,_,pmax=terminal(A,Q,F)
        for f in (0.,.1,.5,1.):
            target=f*pmax; z=reverse_target(A,B,F,target)
            assert z['status']=='CONDITIONAL_CURRENT_WITNESS'; checks+=1
            err=abs(z['load_input']-target); worst=max(worst,err)
            assert err<1e-10; checks+=1
            assert np.allclose(A@z['state']+B@z['required_current'],F); checks+=1
            assert np.isclose(z['loss_metric_current_norm'],(1-np.sqrt(1-f))*np.sqrt(pmax)); checks+=1
        assert reverse_target(A,B,F,1.01*pmax)['status']=='ABOVE_IDEAL_BOUND'; checks+=1
    print(f'{checks}/{checks} reverse target checks PASS; max work residual {worst:.3g}')


if __name__=='__main__': main()
