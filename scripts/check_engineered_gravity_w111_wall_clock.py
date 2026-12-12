"""Use the existing exact W99/W110 spline owners on actual corrected wall lanes."""
import argparse,json
from pathlib import Path
from fractions import Fraction as F
import numpy as np
from scipy.interpolate import CubicSpline
from check_engineered_gravity_w99_bulk_interval import Spline
from check_engineered_gravity_w110_flat_start import FlatStartWeights
from check_engineered_gravity_w111_wall_join import sha

PIN='775fd3d152a3822be7a86287115ab92a5f75d875d8e075cf471f547ff07bbaba'
def run(path):
    r=json.loads(path.read_text());assert r['bulk_sha256']==PIN and not r['source_admission'];u=r['flat_start'];assert u['h_initial_derivative']==u['ht_initial_derivative']==0
    rows=u['rows'];ts=np.array([a['t'] for a in rows]);base=Spline(ts);flat=FlatStartWeights(base)
    assert flat.weights(ts[0],1)==tuple(F(0) for _ in ts)
    for i,t in enumerate(ts):assert flat.weights(t,0)==tuple(F(int(j==i)) for j in range(len(ts)))
    names=[a+s for a in ('T','C','R') for s in ('','_nonelastic','_elastic')]
    arrays={key:np.array([np.array(a[key]['real'])+1j*np.array(a[key]['imag']) for a in rows]) for key in names}
    assert all(np.count_nonzero(a[0])==0 for a in arrays.values())
    def rat(A):return np.vectorize(lambda x:F(float(x)),otypes=[object])(A)
    def eval_w(w,A):return sum((a*q for a,q in zip(A,w) if q),np.full(A.shape[1:],F(0),object))
    rational={k:(rat(a.real),rat(a.imag)) for k,a in arrays.items()}
    spl={k:CubicSpline(ts,a,axis=0,bc_type=((1,np.zeros_like(a[0])),'not-a-knot')) for k,a in arrays.items()}
    old={k:CubicSpline(ts,a,axis=0) for k,a in arrays.items()};counts=0;maxscaled=0.;maxchange={k:0. for k in names};start={}
    for k,a in rational.items():
        start[k]=float(np.max(abs(np.asarray(eval_w(base.weights(ts[0],1),a[0]),float)+1j*np.asarray(eval_w(base.weights(ts[0],1),a[1]),float))))
    for t in np.linspace(ts[0],ts[-1],17):
        for d in (0,1,2):
            w=flat.weights(t,d);v={k:tuple(eval_w(w,a) for a in pair) for k,pair in rational.items()}
            for k,pair in v.items():
                z=np.asarray(pair[0],float)+1j*np.asarray(pair[1],float);oracle=spl[k](t,d);scale=max(1.,float(np.max(abs(oracle))),float(np.max(abs(z))))
                maxscaled=max(maxscaled,float(np.max(abs(z-oracle)))/scale);np.testing.assert_allclose(z,oracle,rtol=1e-9,atol=1e-10*scale);counts+=1
                if d==0:maxchange[k]=max(maxchange[k],float(np.max(abs(z-old[k](t)))))
            for name in ('T','C','R'):
                for side in range(2):
                    p=rational[name][side]-rational[name+'_nonelastic'][side]-rational[name+'_elastic'][side]
                    assert np.array_equal(v[name][side]-v[name+'_nonelastic'][side]-v[name+'_elastic'][side],eval_w(w,p))
    return dict(wall_join_sha256=sha(path),old_initial_derivative_max=start,corrected_initial_derivative='exact rational zero all nine lanes',comparisons=counts,max_scaled_discrepancy=maxscaled,max_interpolation_change=maxchange,source_admission=False,physical_admission=False,scope='same original samples of corrected upstream wall history, W110 mixed spline, all signed addition seams retained; no bulk/runtime evolution yet')

def main():
    p=argparse.ArgumentParser();p.add_argument('--wall-join',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();r=run(a.wall_join);a.output.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2))
if __name__=='__main__':main()
