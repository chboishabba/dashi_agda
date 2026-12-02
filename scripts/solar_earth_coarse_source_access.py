"""Coarse Earth source access before downstream conversion.

Reuse the original planar operator and real multiport source geometry.
All numerical examples are conditional surrogate results, not observed power.
Exact symbolic controls cover motional induction and signed work.
"""
import numpy as np
import sympy as S
from check_smith_filsinger_solar_ground_p1 import operator,world
from solar_multiport_access_geometry import source_geometry

def realify(R,v):
    R=S.Matrix(R);v=S.Matrix(v)
    if R!=R.H or v.shape!=(R.rows,1):raise ValueError('Hermitian source geometry')
    X=R.applyfunc(S.re);Y=R.applyfunc(S.im)
    return X.row_join(-Y).col_join(Y.row_join(X)),v.applyfunc(S.re).col_join(v.applyfunc(S.im))

def exact_access(Z,v,K=None):
    """RMS complex source v, series impedance Z, real current chart K
    in doubled real coordinates. Outer ceiling; not a broadband load."""
    Z=S.Matrix(Z);v=S.Matrix(v)
    R=(Z+Z.H)/2
    RR,vv=realify(R,v)
    if K is None:K=S.eye(RR.rows)
    return source_geometry(RR,vv,K)

def emf_geometry(r,theta,rdot,tdot,N,A,B):
    """B is an explicit symbolic function of r, fixed linked area and turns."""
    flux=N*A*B*S.cos(theta)
    return S.factor(-S.diff(flux,r)*rdot-S.diff(flux,theta)*tdot)

def plane_case(f,lam,sp,sh,sigma,polarization=None,h=110e3,va=1e6):
    op=operator(f,lam,sp,sh,sigma,h,va)
    ya,C,D,F,Yg,sheet,M,Z=op
    V=np.linalg.solve(M,2*ya*np.eye(2))
    R=(Z+Z.conj().T)/2
    if np.linalg.eigvalsh(R)[0]<=0:raise ValueError('non-SPD source')
    # All complex source polarizations, arbitrary independently matched
    # two-port currents. This is a pointwise optimistic outer relaxation.
    H=V.conj().T@np.linalg.solve(R,V)/(4*ya)
    ev,U=np.linalg.eigh((H+H.conj().T)/2)
    if ev[0]<-1e-10 or ev[-1]>1+1e-8:raise ValueError('passive ceiling violation')
    a=np.array([1,0],complex) if polarization is None else np.asarray(polarization,complex)
    if a.shape!=(2,) or np.linalg.norm(a)==0:raise ValueError('source polarization')
    a=a/np.linalg.norm(a);v=V@a;i=np.linalg.solve(R,v)/2
    cap=float(np.vdot(a,H@a).real)
    eg=v-Z@i;hg=Yg@eg+i;es=C@eg+D@hg;hs=F@eg+C@hg
    inc=ya*np.vdot(a,a).real;ref=ya*np.vdot(es-a,es-a).real
    ion=np.vdot(es,sheet@es).real;soil=np.vdot(eg,Yg@eg).real
    load=np.vdot(i,eg).real
    if abs(inc-ref-ion-soil-load)>1e-8*inc or abs(load/inc-cap)>1e-8:
        raise ValueError('matched ceiling ledger mismatch')
    # Actual restricted real direction + resistive conductance comparator.
    # Not an all-passive optimum; original world() replays fixed TE/TM input.
    lower=0.
    for theta in np.linspace(0,np.pi,181):
        u=np.array([np.cos(theta),np.sin(theta)])
        z=u@Z@u
        lower=max(lower,float(abs(u@v)**2/(2*(abs(z)+z.real)*inc)))
    if lower>cap+1e-9:raise ValueError('candidate above ceiling')
    return dict(f_Hz=f,wavelength_km=lam,pedersen_S=sp,hall_S=sh,soil_S_m=sigma,
        polarization=[(float(x.real),float(x.imag)) for x in a],
        resistive_candidate=lower,fixed_source_outer=cap,
        best_polarization_outer=float(ev[-1]),worst_polarization_outer=float(ev[0]),
        reflection_fraction=float(ref/inc),ionosphere_loss_fraction=float(ion/inc),
        soil_loss_fraction=float(soil/inc),access_gap=cap-lower,
        physical_admission=False)

def fixture():
    r,t,rd,td,N,A,b=S.symbols('r theta rdot thetadot N A B0',real=True)
    E=emf_geometry(r,t,rd,td,N,A,b/r**2)
    assert S.simplify(E-N*A*b*(2*rd*S.cos(t)/r**3+td*S.sin(t)/r**2))==0
    assert E.subs({rd:0,td:0})==0
    # Uniform translation closed polygon: sum segment displacement is zero.
    vx,vy,vz,bx,by,bz=S.symbols('vx vy vz bx by bz',real=True)
    V=S.Matrix([vx,vy,vz]);B=S.Matrix([bx,by,bz])
    edges=[S.Matrix([1,0,0]),S.Matrix([0,1,0]),S.Matrix([-1,-1,0])]
    assert S.expand(sum(V.cross(B).dot(e) for e in edges))==0
    # Complex source geometry: imaginary voltage must not be discarded.
    z=exact_access(S.eye(2),S.Matrix([1,S.I]))
    assert z['cap']==S.Rational(1,2)
    k=S.Matrix([1,0,0,0])
    assert exact_access(S.eye(2),S.Matrix([1,S.I]),k)['cap']==S.Rational(1,4)
    print('PASS symbolic orbital/orientation, closed-loop null and complex source access controls',flush=True)

def main():
    import argparse,json,time
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('--work');p.add_argument('--cases',type=int,default=8)
    args=p.parse_args();fixture()
    if not args.work:return
    if args.cases<1:p.error('positive case budget')
    from itertools import product
    from hashlib import sha256
    import sys
    # 108 original environmental cases; this is NOT a measured joint feasible set.
    cases=list(product((.005,.05),(100,1000,10000),(3,5,20),(0,5),(.001,.01,.1)))
    path=Path(args.work);path.mkdir(parents=True,exist_ok=True)
    identity=dict(sources={n:sha256(Path(__file__).with_name(n).read_bytes()).hexdigest() for n in
       ('solar_earth_coarse_source_access.py','check_smith_filsinger_solar_ground_p1.py','solar_multiport_access_geometry.py')},
       numpy=np.__version__,sympy=S.__version__,cases=[list(x) for x in cases])
    manifest=path/'identity.json'
    def save(p,z):
        tmp=p.with_suffix('.tmp');tmp.write_text(json.dumps(z,indent=2));tmp.replace(p)
    if manifest.exists():
        if json.loads(manifest.read_text())!=identity:raise ValueError('changed campaign identity')
    else:save(manifest,identity)
    start=time.monotonic();made=0;rows=[]
    for j,c in enumerate(cases):
        p=path/f'case-{j:03d}.json'
        if p.exists():z=json.loads(p.read_text())
        else:
            if made>=args.cases:sys.exit(75)
            z=plane_case(*c);save(p,z);made+=1
            rate=made/max(time.monotonic()-start,1e-9)
            print('case',j+1,'/',len(cases),'cases/s',rate,'ETA_s',(len(cases)-j-1)/rate,flush=True)
        rows.append(z)
    save(path/'summary.json',dict(status='CONDITIONAL_SOURCE_ACCESS_OUTER_AND_CANDIDATE',physical_admission=False,
        best_candidate=max(rows,key=lambda r:r['resistive_candidate']),
        best_fixed_source=max(rows,key=lambda r:r['fixed_source_outer']),
        best_polarization=max(rows,key=lambda r:r['best_polarization_outer']),
        rows=rows))
if __name__=='__main__':main()
