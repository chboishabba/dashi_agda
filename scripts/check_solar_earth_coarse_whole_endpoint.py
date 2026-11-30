"""Bounded restartable upstream whole-endpoint campaign.

Run only locally. No source observations synthesized or inferred from
regional ionosphere dissipation. Synthetic SI source levels are stress tests.
"""
import argparse,json,time,sys,signal,hashlib
from pathlib import Path
from itertools import product
import numpy as np
import sympy as S
import solar_earth_coarse_source_access as plane
import solar_earth_coarse_finite_access as finite
import solar_earth_planetary_motion_work as motion
import solar_earth_source_history_budget as history
from functools import lru_cache

def save(path,obj):
    tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(obj,indent=2));tmp.replace(path)

def main():
    p=argparse.ArgumentParser();p.add_argument('--work',required=True);p.add_argument('--seconds',type=int,default=85)
    p.add_argument('--cases',type=int,default=24);a=p.parse_args()
    if not 0<a.seconds<=90 or a.cases<1:p.error('bounded execution')
    def timeout(*_):raise SystemExit(75)
    signal.signal(signal.SIGALRM,timeout);signal.alarm(a.seconds)
    plane.fixture();finite.fixture();motion.fixture();history.fixture()
    ns=finite.original();ns['shell']=lru_cache(maxsize=4)(ns['shell']);root=Path(a.work);root.mkdir(parents=True,exist_ok=True)
    # Same planar 108 cases, then finite SI shell in declared separate
    # domain; don't multiply these different carrier efficiencies.
    grid=[('plane',list(x)) for x in product((.005,.05),(100,1000,10000),(3,5,20),(0,5),(.001,.01,.1))]
    grid += [('finite',list(x)) for x in product((.005,.05,3.915,7.83),(1.,1e6),(1.,1.5,2.),(0.,np.pi/2),(.00001,.01),(0.001,1.))]
    names=('check_solar_earth_coarse_whole_endpoint.py','solar_earth_coarse_source_access.py',
           'solar_earth_coarse_finite_access.py','solar_earth_planetary_motion_work.py','solar_earth_source_history_budget.py',
           'check_smith_filsinger_solar_ground_p1.py','check_smith_filsinger_solar_si_covariance.py',
           'solar_multiport_access_geometry.py')
    identity=dict(grid=grid,source_hashes={n:hashlib.sha256(Path(__file__).with_name(n).read_bytes()).hexdigest() for n in names},
                  numpy=np.__version__,sympy=S.__version__)
    # JSON canonicalize tuples / numpy scalars for exact restart identity.
    identity=json.loads(json.dumps(identity))
    ip=root/'identity.json'
    if ip.exists():
        if json.loads(ip.read_text())!=identity:raise ValueError('changed source or campaign')
    else:save(ip,identity)
    start=time.monotonic();done=0;rows=[]
    for j,(kind,args) in enumerate(grid):
        path=root/f'case-{j:04d}.json'
        if path.exists():r=json.loads(path.read_text())
        else:
            if done>=a.cases:raise SystemExit(75)
            r=dict(kind=kind,args=args,result=plane.plane_case(*args) if kind=='plane' else finite.finite_case(ns,*args))
            save(path,r);done+=1;rate=done/max(time.monotonic()-start,1e-9)
            print(f'{j+1}/{len(grid)} {kind} rate={rate:.3f} cases/s ETA={(len(grid)-j-1)/rate:.1f}s',flush=True)
        if r['kind']!=kind or r['args']!=args:raise ValueError('checkpoint chart')
        rows.append(r['result'])
    signal.alarm(0)
    f=[x for x in rows if 'incident_W' in x];pl=[x for x in rows if 'fixed_source_outer' in x]
    save(root/'summary.json',dict(status='CONDITIONAL_COARSE_ENDPOINT',physical_admission=False,
       plane_count=len(pl),finite_count=len(f),
       best_plane_outer=max(pl,key=lambda x:x['best_polarization_outer']),
       best_finite_candidate=max(f,key=lambda x:x['passive_resistive_candidate_W']),
       best_finite_outer=max(f,key=lambda x:x['conditional_complex_outer_W']),rows=rows))
if __name__=='__main__':main()
