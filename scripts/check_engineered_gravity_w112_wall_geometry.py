"""Original independent quadratic wall geometry on the retained W110 bulk cut.
The local source slices are distinct from a full owner.pins() replay.
"""
import argparse,hashlib,json,time
from pathlib import Path
from types import SimpleNamespace
import numpy as np
from scipy.interpolate import CubicSpline

PIN='775fd3d152a3822be7a86287115ab92a5f75d875d8e075cf471f547ff07bbaba'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def blob(p):
    b=Path(p).read_bytes();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def run(path,work,owner):
    assert sha(path)==PIN
    with np.load(path,allow_pickle=False) as f:d={k:f[k] for k in f.files}
    cfg=json.loads(str(d['config']));H=SimpleNamespace(kh=d['kh']);hist=CubicSpline(d['clock'],d['states'],axis=0);rot=d['rotation'];Q=rot.T@np.diag([0.,1.,-1.])@rot;table=owner.kernel_tables(cfg['K'],cfg['mode_k'],cfg['nodes'],Q)
    work.mkdir(parents=True,exist_ok=True);rows=[];start=time.monotonic()
    for i,t in enumerate(d['t']):
        p=work/('wall-%03d.npz'%i)
        if p.exists():
            with np.load(p,allow_pickle=False) as f:
                assert str(f['bulk_sha256'])==PIN and float(f['t'])==float(t) and str(f['checker_sha256'])==sha(__file__)
                g={k:f[k] for k in f.files if k not in ('bulk_sha256','t','checker_sha256')}
        else:
            interp,defect=owner.bulk_jets(H,hist,t,0.);v=owner.source_at(t,0.,interp,table)
            for name,a in zip(('Q','raw','swap','negative','gauge_quadratic','gauge_gradient'),v[:6]):np.testing.assert_array_equal(a,d[name][i,0])
            np.testing.assert_array_equal(defect,d['jet_defect'][i,0]);g=v[6]
            assert all(np.isfinite(a).all() for a in g.values())
            tmp=p.with_suffix('.tmp')
            with tmp.open('wb') as f:np.savez_compressed(f,bulk_sha256=PIN,t=t,checker_sha256=sha(__file__),**g)
            tmp.replace(p)
        assert all(np.isfinite(a).all() for a in g.values());rows.append(g)
        print('actual original wall',i+1,len(d['t']),'seconds',time.monotonic()-start,flush=True)
    names=set(rows[0]);assert all(set(g)==names for g in rows)
    out={k:np.array([g[k] for g in rows]) for k in sorted(names)}
    # Gauss/Codazzi are independent geometric contractions on the same pair carrier.
    maximum=lambda a:float(np.max(abs(a)))
    checks=dict(codazzi_ricci=maximum(out['codazzi']-out['ricci_normal']),gauss_einstein=maximum(out['gauss_scalar']-out['normal_einstein']),gauss_tensor=maximum(out['gauss_tensor_defect']))
    assert sha(path)==PIN
    np.savez_compressed(work/'wall-geometry.npz',bulk_sha256=PIN,t=d['t'],**out)
    return dict(pairs=len(table),rows=len(rows),geometric_fields=sorted(names),checks=checks,source_admission=False,physical_admission=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--bulk',type=Path,required=True);p.add_argument('--work',type=Path,required=True);a=p.parse_args()
    import check_f8_original_retarded_all_sector as owner
    assert blob(owner.__file__)=='02de72db39ea27abb598d0f586399f9d1ce3e839';owner.pins()
    print(json.dumps(run(a.bulk,a.work,owner),indent=2),flush=True)
if __name__=='__main__':main()
