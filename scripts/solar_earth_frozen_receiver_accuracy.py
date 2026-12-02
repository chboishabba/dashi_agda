"""A posteriori arithmetic check of two EXISTING normalized finite models.

Frozen binary coefficient ingress. Certifies algebraic solution of that
finite system only, NOT radial integration, geometry truncation, physical
source, calibrated impedance, or hardware. No parameter sweep/design.
Original executed donor prefixes and equations retained.
"""
import argparse,hashlib,json,sys,time
from pathlib import Path
import numpy as np
import sympy as S

HERE=Path(__file__).resolve().parent
APERTURE='06d683bd2dfd24d4ad9de0620ef3718001fdbe36'
METRIC='1f3ee2625ede999147386b8f94e9078d29c94e65'

def pinned(name,sha):
    p=HERE/name;raw=p.read_bytes()
    if hashlib.sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()!=sha:
        raise ValueError('donor identity mismatch')
    return p,raw.decode()

def original():
    p,src=pinned('check_smith_filsinger_finite_aperture.py',APERTURE)
    m,_=pinned('check_smith_filsinger_metric_charge_weld.py',METRIC)
    prefix,sep,_=src.partition('\n# Exact work adjoint')
    if not sep:raise ValueError('donor prefix boundary')
    old=sys.argv
    try:
        sys.argv=[str(p),str(m)];ns={}
        exec(compile(prefix,str(p),'exec'),ns)
    finally:sys.argv=old
    return ns

def q(x):
    x=float(x)
    if not np.isfinite(x):raise ValueError('nonfinite coefficient')
    return S.Rational(*x.as_integer_ratio())

def z(x):
    return q(np.real(x))+S.I*q(np.imag(x))

def M(x):
    a=np.asarray(x)
    if a.ndim!=2:raise ValueError('matrix shape')
    return S.Matrix(a.shape[0],a.shape[1],lambda i,j:z(a[i,j]))

def abs1(x):
    return abs(S.re(x))+abs(S.im(x))

def row_norms(A):
    return [sum((abs1(A[i,j]) for j in range(A.cols)),S.S.Zero)
            for i in range(A.rows)]

def cert(A,b,x,B):
    """Exact rational-complex residual and approximate inverse check.
    Use the complex modulus majorant |Re|+|Im|, a submultiplicative norm.
    If ||I-BA||<1, a unique solution exists and the component radii
    follow from the Neumann inverse bound. No floating condition
    estimate is trusted. Return refusal if the certificate fails."""
    n=A.rows
    if A.shape!=(n,n) or B.shape!=(n,n) or b.shape!=x.shape or b.shape!=(n,1):
        raise ValueError('solve shape')
    E=S.eye(n)-B*A;rows=row_norms(E);rho=max(rows)
    r=b-A*x;u=B*r
    if rho>=1:return dict(status='REFUSED_INVERSE_RESIDUAL',rho=rho)
    R=max(abs1(v) for v in u)/(1-rho)
    radii=[abs1(u[i])+rows[i]*R for i in range(n)]
    return dict(status='CERTIFIED_FROZEN_SOLVE',rho=rho,radii=radii,
                global_radius=R,residual_max=max(abs1(v) for v in r))

def square_range(v,r):
    """Rectangle enclosure from complex magnitude-majorant radius."""
    if r<0:raise ValueError('negative radius')
    a,b=abs(S.re(v)),abs(S.im(v))
    return max(0,a-r)**2+max(0,b-r)**2,(a+r)**2+(b+r)**2

def fixture():
    A=S.Matrix([[2,S.I],[0,3]]);b=S.Matrix([1,2]);B=A.inv()
    x=B*b+S.Matrix([S.Rational(1,100),0]);r=cert(A,b,x,B)
    assert r['rho']==0 and r['radii']==[S.Rational(1,100),0]
    assert cert(A,b,x,S.zeros(2))['status']=='REFUSED_INVERSE_RESIDUAL'
    assert square_range(3+4*S.I,0)==(25,25)
    assert square_range(0,1)==(0,2)

def assemble(ns,f):
    """Same original four-edge native circuit, same original historical
    aperture and incident mode. Retain the displacement, magnetic,
    polarization and circuit unknowns instead of chained linear solves.
    Freeze the original radial output Z,V and geometric trace T.
    All subsequent coefficient arithmetic is exact on binary ingress."""
    _,_,_,_,_,Z,V=ns['shell'](f);T=ns['overlap'](1.,1.)[0][:4]
    Z,V,T=map(M,(Z,V,T))
    Da,L,N0,Ac,K,Dloss=map(lambda k:M(ns[k]),('Da','L','N0','Ac','Kc','Dloss'))
    w=q(f/7.83);coupling=q(10.)*q(np.sqrt(.03));jw=S.I*w
    # x=(field6, displacement4, magnetic2, polarization2, circuit9, current4)
    A=S.zeros(27);b=S.zeros(27,1)
    F=slice(0,6);D=slice(6,10);H=slice(10,12);P=slice(12,14);C=slice(14,23);J=slice(23,27)
    A[F,F]=S.eye(6);A[F,J]=Z*T.T;b[F,0]=V[:,0]
    A[D,D]=N0;A[D,F]=-T
    A[H,H]=S.Rational(3,2)*jw*S.eye(2);A[H,F]=Da*T
    A[P,P]=(4-w*w+S.Rational(2,3)*jw)*S.eye(2);A[P,F]=-S.Rational(3,2)*L.T*T
    A[C,C]=jw*S.eye(9)-Ac;A[C,F]=-coupling*K.T*L.T*T/2
    A[J,J]=S.eye(4);A[J,F]=-Dloss*T;A[J,D]=-jw*S.eye(4)
    A[J,H]=Da.T;A[J,P]=-jw*L;A[J,C]=-coupling*L*K
    return A,b,T

def replay(ns,f):
    A,b,T=assemble(ns,f)
    an=np.array(A.tolist(),complex);bn=np.array(b.tolist(),complex)
    x=M(np.linalg.solve(an,bn));B=M(np.linalg.inv(an))
    c=cert(A,b,x,B)
    if c['status']!='CERTIFIED_FROZEN_SOLVE':return c
    i=22 # last native circuit state
    lo,hi=square_range(x[i],c['radii'][i]);factor=q(.52)
    useful=(lo*factor,hi*factor)
    # Independently reproduce the historical floating chained solution.
    _,_,_,_,_,Z,V=ns['shell'](f);T0=ns['overlap'](1.,1.)[0][:4]
    Y=np.column_stack([ns['native'](f,e)[0] for e in np.eye(4)])
    field=np.linalg.solve(np.eye(6)+Z@T0.T@Y@T0,V[:,0])
    old=ns['native'](f,T0@field)[1]
    reported=q(old)
    # Compare, but do not demand the old chained path fall inside the
    # enclosure: it uses other rounded intermediate arithmetic.
    return dict(status=c['status'],inverse_defect=c['rho'],
        solve_residual=c['residual_max'],terminal_state_radius=c['radii'][i],
        useful_lower=useful[0],useful_upper=useful[1],
        relative_interval_width=(useful[1]-useful[0])/useful[0] if useful[0]>0 else None,
        historical_path_output=reported,
        historical_path_inside_frozen_interval=useful[0]<=reported<=useful[1],
        historical_path_absolute_disagreement=max(0,useful[0]-reported,reported-useful[1]),
        radial_and_trace_error_enclosed=False,physical_admission=False)

def main():
    p=argparse.ArgumentParser();p.add_argument('--work',type=Path);a=p.parse_args()
    fixture()
    if a.work is None:return
    a.work.mkdir(parents=True,exist_ok=True)
    identity=dict(owner=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  aperture=APERTURE,metric=METRIC,numpy=np.__version__,sympy=S.__version__)
    def save(p,v):
        t=p.with_suffix('.partial');t.write_text(json.dumps(v,default=str,indent=2)+'\n');t.replace(p)
    ip=a.work/'identity.json'
    if ip.exists():
        if json.loads(ip.read_text())!=identity:raise ValueError('checkpoint identity mismatch')
    else:save(ip,identity)
    ns=original();start=time.monotonic();made=0
    # Only the two previously reported cases, no search or extrapolation.
    for k,f in enumerate((.005,7.83)):
        path=a.work/f'row-{k}.json'
        if path.exists():continue
        out=replay(ns,f);save(path,out);made+=1
        rate=made/max(time.monotonic()-start,1e-9)
        print('case',k+1,'/2',out['status'],'cases/s',rate,'ETA_s',(1-k)/rate,flush=True)
    save(a.work/'summary.json',dict(status='FROZEN_COEFFICIENT_AUDIT',rows=[json.loads((a.work/f'row-{k}.json').read_text()) for k in range(2)],physical_admission=False))
if __name__=='__main__':main()
