"""Original bare/repaired material Euler + independently evolved Einstein mass.
Constraint reconstruction remains an independent comparator; no projection.
Finite source-identical comparison, not global Cauchy acceptance.
"""
import argparse
import hashlib
import json
import time
import types
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_simpson

PINS={
    'check_tov_original_radial_history.py':'3ce93aa4a12b17d7f3edf15f3f8c3316f7659a9b',
    'check_tov_repaired_compatible_initial_data.py':'58400eb66a9620b3f9806688a1901d895fe40c57',
}

def pin():
    for name,want in PINS.items():
        b=Path(__file__).with_name(name).read_bytes()
        got=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        if got!=want:raise ValueError(('source changed',name,got))

def fields(y,r,J,Z,m,repaired):
    import check_tov_original_radial_history as original
    coeff,_=original.source(repaired)
    yy=y.copy();rr=r.copy();yy[0]=1e-7;rr[0]=yy[0]*J[0]
    D,H,Dy,Dr,Hy=coeff(yy,rr)
    if min(J)<=0 or min(D[:-1])<=0 or r[0]!=0 or m[0]!=0:
        raise ValueError('outside original material chart')
    f=1-2*np.divide(m,r,out=np.zeros_like(r),where=r>0)
    if min(f)<=0:raise ValueError('nonpositive f')
    rho=D*(f/J**2+Z**2)+H
    p=D*(f/J**2+Z**2)-H
    fr=np.divide(1-f,r,out=np.zeros_like(r),where=r>0)-8*np.pi*r*rho
    nu=np.divide(m+4*np.pi*r**3*p,r*r*f,out=np.zeros_like(r),where=r>0)
    # Direct lapse constraint rather than substituting mass-constraint identity
    # off shell. N(R)^2=f(R) is original gauge, not a mass projection.
    l=cumulative_simpson(J*nu,x=y,initial=0.)
    N=np.sqrt(f[-1])*np.exp(l-l[-1])
    ft=-16*np.pi*r*D*f*N*Z/J
    return D,H,Dy,Dr,Hy,m,f,N,rho,p,fr,nu,ft

def rhs(y,state,repaired):
    import check_tov_original_radial_history as original
    r,J,Z,m=state
    f=fields(y,r,J,Z,m,repaired)
    # Reuse literal Euler implementation and its simple-zero wall limit;
    # replace only the field-provider closure with the independent mass state.
    env=dict(vars(original))
    env['fields']=lambda *args:f
    stage=types.FunctionType(original.stage.__code__,env)
    a,d=stage(y,state[:3],repaired)
    D,H=f[:2];pm=D*(f[6]/J**2-Z**2)-H
    mdot=-4*np.pi*r*r*pm*a[0]
    alternate=-r*f[-1]/2+a[0]*4*np.pi*r*r*f[8]
    np.testing.assert_allclose(mdot,alternate,atol=2e-13,rtol=2e-13)
    return np.vstack([a,mdot]),d,pm

def record(y,state,repaired,t,M0):
    import check_tov_original_radial_history as original
    a,d,pm=rhs(y,state,repaired);r,J,Z,m=state
    independent=original.fields(y,r,J,Z,repaired)
    grad=lambda x:np.gradient(x,y,edge_order=2)
    R=r[-1];v=a[0,-1];f=d['f'][-1];N=d['N'][-1]
    exterior=1-2*M0/R
    if min(f,exterior,N*N-v*v/f,exterior-v*v/exterior)<=0 or R>=2:
        raise ValueError('invalid receiver or wall')
    return dict(t=t,state=state.tolist(),mass_reconstructed=independent[5].tolist(),
        mass_constraint=(m-independent[5]).tolist(),
        differential_mass_constraint=(grad(m)-4*np.pi*r*r*J*d['rho']).tolist(),
        lapse_constraint=(grad(np.log(d['N']))-J*d['nu']).tolist(),
        radial_metric_constraint=(grad(d['f'])-J*d['fr']).tolist(),
        label_constraint=(grad(r)-J).tolist(),
        signed_mass_flux=a[3].tolist(),material_pressure=pm.tolist(),
        eulerian_pressure=d['p'].tolist(),wall_trace=d['wall_trace'],
        wall_stress=d['wall_stress'],wall_mass_flux=float(a[3,-1]),
        wall_mass_drift=float(m[-1]-M0),
        wall_reconstruction_drift=float(independent[5][-1]-M0),
        clock_jump=float(N*N-v*v/f-(exterior-v*v/exterior)),
        receiver=original.receiver(M0))

def write(path,rows,config):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(dict(config=config,rows=rows,scope='finite independent mass evolution; constraints retained'),allow_nan=False)+'\n')
    tmp.replace(path)

def main():
    import check_tov_original_radial_history as original
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=128);p.add_argument('--steps',type=int,default=2)
    p.add_argument('--dt',type=float,default=.0001);p.add_argument('--speed',type=float,default=.02)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args();pin()
    if a.n<32 or not 0<a.dt<.1/a.n or a.steps<1 or a.steps*a.dt>.01:p.error('short comparison only')
    config=dict(n=a.n,steps=a.steps,dt=a.dt,speed=a.speed,pins=PINS,
                implementation=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    a.output.parent.mkdir(parents=True,exist_ok=True)
    rows=[]
    if a.output.exists():
        old=json.loads(a.output.read_text())
        if old['config']!=config:raise ValueError('checkpoint identity mismatch')
        rows=old['rows']
    y=np.linspace(0,1,a.n+1);start=time.monotonic()
    for j,(repaired,speed) in enumerate((b,v) for b in (False,True) for v in (0.,a.speed,-a.speed)):
        if j<len(rows):
            run=rows[j];hist=run['history'];state=np.asarray(hist[-1]['state'])
            M0=run['M0'];i0=len(hist)-1
        else:
            S=np.array(original.initial(y,repaired,speed))
            m=original.fields(y,*S,repaired)[5];state=np.vstack([S,m])
            M0=float(m[-1]);hist=[record(y,state,repaired,0.,M0)];i0=0
            rows.append(dict(repaired=repaired,speed=speed,M0=M0,history=hist))
            write(a.output,rows,config)
        for i in range(i0,a.steps):
            k,_,_=rhs(y,state,repaired)
            b,_,_=rhs(y,state+a.dt*k/2,repaired)
            state=state+a.dt*b
            if not np.isfinite(state).all():raise ValueError('nonfinite state')
            hist.append(record(y,state,repaired,(i+1)*a.dt,M0))
            write(a.output,rows,config)
        elapsed=max(time.monotonic()-start,1e-9)
        print('mass flux path',j+1,'/6','rate',(j+1)/elapsed,'ETA',(5-j)*elapsed/(j+1),
              'wall drift',hist[-1]['wall_mass_drift'],
              'reconstruction drift',hist[-1]['wall_reconstruction_drift'],flush=True)
    print('complete finite original mass-flux comparator; inspect signed constraints, no continuum promotion',flush=True)

if __name__=='__main__':main()
