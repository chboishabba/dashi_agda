"""Exact endpoint repair for original zero-jet bulk sources.
Same rational weight interface as W99/W108. No wall/controller promotion.
"""
import argparse,hashlib,json,math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from types import SimpleNamespace
import numpy as np
from scipy.interpolate import CubicSpline
from check_engineered_gravity_w110_bulk_capture import bulk_only,exact_corner,blob


class FlatStartWeights:
    """Add the first interior knot back to a not-a-knot cubic spline.
    Uses a zero-sample correction, preserving all sample values and the
    terminal not-a-knot condition. Exact initial derivative zero.
    """
    def __init__(self,base):
        self.base=base;self.x=base.x;self.h=base.h;assert len(self.x)>=4
        self.b=tuple(self.truncated(x,0) for x in self.x)
        self.w0=base.weights(self.x[0],1);self.den=self.psi(self.x[0],1)
        assert self.den!=0
    def truncated(self,x,d):
        x=F(float(x));assert d in (0,1,2)
        return max(F(0),x-self.x[1])**(3-d)*F(math.factorial(3),math.factorial(3-d))
    def psi(self,x,d):
        return self.truncated(x,d)-sum(a*b for a,b in zip(self.base.weights(x,d),self.b))
    @lru_cache(maxsize=1024)
    def weights(self,x,d):
        r=self.psi(x,d)/self.den
        return tuple(a-r*b for a,b in zip(self.base.weights(x,d),self.w0))


def mixed_spline(t,y):
    # Only call once actual original zero-jet initial derivative is justified.
    assert np.count_nonzero(y[0])==0
    return CubicSpline(t,y,axis=0,bc_type=((1,np.zeros_like(y[0])),'not-a-knot'))


def verify_weights(base,ts,V):
    q=FlatStartWeights(base(ts));assert all(x==0 for x in q.weights(q.x[0],1))
    for j,t in enumerate(ts):assert q.weights(float(t),0)==tuple(F(int(i==j)) for i in range(len(ts)))
    # Independent SciPy mixed boundary implementation, all complex components.
    s=mixed_spline(ts,V);err=0.;count=0
    for t in np.linspace(ts[0],ts[-1],17):
        for d in (0,1,2):
            w=np.array([float(a) for a in q.weights(float(t),d)]);v=np.tensordot(w,V,axes=1);g=s(t,d)
            err=max(err,float(np.max(abs(v-g))));np.testing.assert_allclose(v,g,rtol=2e-10,atol=1e-11);count+=1
    return dict(weight_comparisons=count,max_abs_error=err)


def campaign(o,base,path,out):
    with np.load(path,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    cfg=json.loads(str(d['config']));assert str(d['scope'])=='bulk-only; not W96 source.npz';assert np.count_nonzero(d['states'][0])==0 and d['clock'][0]==1
    H=SimpleNamespace(kh=d['kh']);hist=CubicSpline(d['clock'],d['states'],axis=0);rot=d['rotation'];Q=rot.T@np.diag([0.,1.,-1.])@rot;table=o.kernel_tables(cfg['K'],cfg['mode_k'],cfg['nodes'],Q)
    ns=[0.,.125];ts=np.linspace(1,cfg['end'],33);V=[];red=[]
    for t in ts:
        a=[];b=[]
        for n in ns:
            interp,_=o.bulk_jets(H,hist,t,n)
            if t==1:assert np.count_nonzero(interp(H.kh))==0
            v=bulk_only(o,t,n,interp,table);a.append(v[4]);b.append(v[0]-v[5])
        V.append(a);red.append(b)
    V=np.array(V);red=np.array(red);rows=[]
    for N in (5,9,17,33):
        step=32//(N-1);t=ts[::step];v=V[::step];r=red[::step];c=exact_corner(t,v,r);old=CubicSpline(t,v,axis=0);fixed=mixed_spline(t,v);dense=np.linspace(1,cfg['end'],257)
        verify=verify_weights(base,t,v);rows.append(dict(source_times=N,inner_normal=c['inner'][4]['abs'],outer_max=max(a['abs'] for a in c['outer']),exact_corner=c,clamped_sample_discrepancy=float(np.max(abs(fixed(t)-v))),clamped_initial_derivative=float(np.max(abs(fixed(t[0],1)))),max_interpolation_change=float(np.max(abs(fixed(dense)-old(dense)))),**verify))
    out.mkdir(parents=True,exist_ok=True);np.savez_compressed(out/'clock-boundary-samples.npz',t=ts,n=ns,V=V,Q_reduced=red)
    result=dict(bulk_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),rows=rows,scope='boundary clock refinement of actual original bulk-only source; flat-start mixed cubic comparison, not physical admission',source_admission=False,physical_admission=False)
    (out/'clock-refinement.json').write_text(json.dumps(result,indent=2)+'\n');return result


def main():
    p=argparse.ArgumentParser();p.add_argument('--bulk',type=Path,required=True);p.add_argument('--work',type=Path,required=True);a=p.parse_args()
    import check_f8_original_retarded_all_sector as owner
    from check_f8_actual_pair_sample import transform
    from check_f8_full_pair_source import jets,ordered
    from check_f8_quadratic_relative_harmonic import ordered_gauge
    import check_engineered_gravity_w99_bulk_interval as W
    assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins();assert blob(W.__file__)=='bcc425bf8aac972471e9029df86f2e1ce329ebef'
    o=SimpleNamespace(geo=owner.geo,bulk_jets=owner.bulk_jets,kernel_tables=owner.kernel_tables,transform=transform,jets=jets,ordered=ordered,ordered_gauge=ordered_gauge)
    print(json.dumps(campaign(o,W.Spline,a.bulk,a.work),indent=2),flush=True)
if __name__=='__main__':main()
