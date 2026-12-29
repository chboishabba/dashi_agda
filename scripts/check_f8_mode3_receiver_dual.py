"""Original mode3 SSPRK3 source-to-receiver dual, weak trace and residual bounds.
Default exact/finite algebra tests; production replay is explicitly opt-in.
No source replacement or pointwise continuum certificate.
"""
import argparse
import hashlib
import json
import math
import os
import time
from pathlib import Path
import numpy as np

DIMS=(3,7,11)


def clock(t):
    return math.asinh(t)-math.sqrt(1+t*t)/t


def coefficients(T,pulse=.065,drive=1.):
    # Literal original producer clock iteration, including endpoint tests.
    t=max(1.,math.exp(T+1)/2)
    for _ in range(7):
        t-=(clock(t)-T)/(math.sqrt(1+t*t)/t**2)
        if t<.5:t=.5
    v=-1/math.sqrt(1+t*t);b=1/t
    ds=T-clock(1);q=2*ds/pulse-1
    amp=(-6*drive*math.sqrt(1-v*v)/b*math.exp(1-1/(1-q*q))
         if 0<ds<pulse else 0.)
    return v,b,amp


def reverse_rk(lam,T,dt,coeff,trans,dy):
    """Reverse all three nonautonomous SSPRK stages; source is spatially fixed.
    trans is the homogeneous stage transpose, with all geometry retained.
    Returns initial covector and exact Euclidean spatial source covector.
    """
    v,b,a=coeff(T+dt/2);z=2*lam/3
    g=-4*dt*a/dy*z[2,:,0,:]
    z=z+dt*trans(z,b,v)
    old=lam/3+3*z/4
    z=z/4
    v,b,a=coeff(T+dt)
    g=g-4*dt*a/dy*z[2,:,0,:]
    z=z+dt*trans(z,b,v)
    v,b,a=coeff(T)
    g=g-4*dt*a/dy*z[2,:,0,:]
    old=old+z+dt*trans(z,b,v)
    g[:,-1]=0;old[...,-1]=0
    return old,g


def receiver_row(slot,kind,q,r,eps,dr,dy,dt,t,vel,ny,nr):
    """Literal producer E4/E5 centred displacement or tangent readout.
    slot=-1,0,+1 is relative to receiver nt; no terminal clock relabel.
    """
    ell=2*q;j=int(math.floor(r/dr));p=r/dr-j;ids=np.arange(j-1,j+3)
    if ids[0]<0 or ids[-1]>=nr-1:raise ValueError('receiver active stencil')
    w=np.array([-p*(p-1)*(p-2)/6,(p+1)*(p-1)*(p-2)/2,-(p+1)*p*(p-2)/2,(p+1)*p*(p-1)/6])
    dw=np.array([-(3*p*p-6*p+2)/6,(3*p*p-4*p-1)/2,-(3*p*p-2*p-2)/2,(3*p*p-1)/6])/dr
    # derivative of third weight: -(3p²-2p-2)/2
    dd=np.array([1-p,3*p-2,1-3*p,p])/dr**2
    fac=(r/eps)**ell;S=math.sqrt(1+t*t)/t;J=-1/(t*math.sqrt(1+t*t))
    out=np.zeros((3,3,ny,nr));scale=-1/(4*t*t) if kind.startswith('E4') else -1/(2*t*t)
    extra=0 if kind.startswith('E4') else 2*S;sign=1 if kind.startswith('E4') else -1
    if slot==0:out[0,q,0,ids]+=fac*scale*sign*(dd+(2*ell+2)*dw/r)
    if kind.endswith('_tangent'):
        a=scale*fac*(S*S*slot/(2*dt)+(J+extra)*(slot==0))
        out[1,q,0,ids]+=a*(1+vel)/2*w;out[2,q,0,ids]+=a*(1-vel)/2*w
    else:
        a=scale*fac*(S*S*(-2 if slot==0 else 1)/dt**2+(J+extra)*slot/(2*dt))
        out[0,q,0,ids]+=a*w
    return out


def weak_trace():
    # U_{2j}=U_0+2dy sum_{i<j} N_{2i+1} by the actual interior constraint.
    # |U0|² <= 2|U2j|² + 8dy² j sum |Nodd|².
    # Average over m+1 even points with m=floor((ny-1)/2).
    rng=np.random.default_rng(11);count=0
    for ny in (5,6,17,32,65):
        dy=2/(ny-1);H=np.full(ny,dy);H[[0,-1]]*=.5;m=(ny-1)//2
        for _ in range(10):
            U=rng.normal(size=(ny,7));N=np.zeros_like(U);N[1:-1]=(U[2:]-U[:-2])/(2*dy)
            bound=4/(dy*(m+1))*np.sum(H[:,None]*U**2,axis=0)+8*dy*m*np.sum(H[:,None]*N**2,axis=0)
            assert np.all(U[0]**2<=bound+1e-12);count+=1
    print('PASS alternate-normal-chain weak wall trace',count)


def algebra():
    # Independent dense affine oracle, with the literal source injection.
    rng=np.random.default_rng(1547);shape=(3,3,4,6);N=np.prod(shape);dy=.12;dt=.003
    active=np.ones(shape,bool);active[...,-1]=False
    L=rng.normal(size=(N,N))*.01;mask=active.ravel();L[~mask,:]=0;L[:,~mask]=0
    def coeff(T):return -.3+.01*T,.8+.02*T,.4+.2*T
    def mat(b,v):return (1+b+v)*L
    def trans(x,b,v):return (mat(b,v).T@x.ravel()).reshape(shape)
    def rhs(x,T,src):
        v,b,a=coeff(T);o=(mat(b,v)@x.ravel()).reshape(shape);o[2,:,0,:]-=4*a/dy*src;o[...,-1]=0;return o
    def forward(x,T,src):
        y=x+dt*rhs(x,T,src);z=.75*x+.25*(y+dt*rhs(y,T+dt,src));return (x+2*(z+dt*rhs(z,T+dt/2,src)))/3
    x=rng.normal(size=shape);x[...,-1]=0;s=rng.normal(size=shape[1::2]);s[:,-1]=0
    # Source shape=(3,nr), last ghost zero.
    obs=[rng.normal(size=shape) for _ in range(4)]
    for o in obs:o[...,-1]=0
    states=[x]
    for i in range(3):states.append(forward(states[-1],i*dt,s))
    direct=sum(np.vdot(a,b) for a,b in zip(obs,states));lam=obs[-1];g=np.zeros_like(s)
    for i in range(2,-1,-1):
        lam,dg=reverse_rk(lam,i*dt,dt,coeff,trans,dy);g+=dg;lam+=obs[i]
    want=np.vdot(lam,x)+np.vdot(g,s)
    assert np.isclose(direct,want,rtol=2e-12,atol=1e-12)
    # Exact producer row parity against independently differentiated cubic.
    from numpy.polynomial import Polynomial
    rr=.345;dr=.1;eps=.04;t=2.;S=np.sqrt(1+t*t)/t;J=-1/(t*np.sqrt(1+t*t));vel=[-.3,-.29,-.28]
    states=rng.normal(size=(3,3,3,4,8));states[...,-1]=0;count=0
    for q in range(3):
        ell=2*q;ids=np.arange(2,6);fac=(rr/eps)**ell
        polys=[Polynomial.fit(ids*dr,st[0,q,0,ids],3).convert() for st in states]
        u=np.array([p(rr) for p in polys])*fac;lap=fac*(polys[1].deriv(2)(rr)+(2*ell+2)*polys[1].deriv()(rr)/rr)
        tang=np.array([fac*Polynomial.fit(ids*dr,((1+v)*st[1,q,0,ids]+(1-v)*st[2,q,0,ids])/2,3).convert()(rr) for st,v in zip(states,vel)])
        for k in ('E4','E5','E4_tangent','E5_tangent'):
            ht=tang[1] if k.endswith('_tangent') else (u[2]-u[0])/(2*dt)
            htt=(tang[2]-tang[0])/(2*dt) if k.endswith('_tangent') else (u[2]-2*u[1]+u[0])/dt**2
            eta=S*S*htt+J*ht
            exact=-(eta+lap)/(4*t*t) if k.startswith('E4') else -(eta+2*S*ht-lap)/(2*t*t)
            got=sum(np.vdot(receiver_row(i-1,k,q,rr,eps,dr,dy,dt,t,vel[i],4,8),states[i]) for i in range(3))
            assert np.isclose(got,exact,rtol=2e-10,atol=1e-8),(q,k,got,exact);count+=1
    print('PASS affine SSPRK3 reverse source identity and receiver rows',count)


def sha(x):return hashlib.sha256(x.tobytes()).hexdigest()


def production(a):
    from warp_stage_adjoint import transpose
    from check_f8_p0_original_same_clock_state import read
    # Validate original simultaneous sidecar, stored wall and source hash.
    read(a.checkpoint,a.sidecar,a.production_json)
    rec=json.loads(a.production_json.read_text())
    with np.load(a.checkpoint,allow_pickle=False) as z:
        identity=z['identity'].item();cfg=json.loads(identity)['config'];dims=tuple(json.loads(identity)['dims'])
    with np.load(a.sidecar,allow_pickle=False) as z:src=z['source'].copy()
    if cfg['normal_order']!=3 or cfg.get('affine_stage') or not cfg['conservative_source']:
        raise ValueError('only original direct mode3 source path')
    nt=cfg['nt'];dt=cfg['dt'];dr=cfg['dr'];dy=cfg['dy'];t=cfg['final_t'];eps=cfg['eps'];_,ny,nr=dims
    T0=clock(1);r=rec['nominal_receiver_r'] if a.place=='receiver' else rec['far_receiver_grid_r']
    coeff=lambda T:coefficients(T,cfg['pulse'],cfg['drive'])
    trans=lambda x,b,v:transpose(x,dr,dy,b,v,3)
    mode=a.mode;kind=a.kind
    ident=json.dumps(dict(schema=1,producer=hashlib.sha256(identity.encode()).hexdigest(),source=sha(src),place=a.place,mode=mode,kind=kind,receiver=r,code=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),transpose=hashlib.sha256(Path(transpose.__code__.co_filename).read_bytes()).hexdigest()),sort_keys=True)
    row=lambda i:receiver_row(i-nt,kind,mode,r,eps,dr,dy,dt,t,coeff(T0+i*dt)[0],ny,nr) if abs(i-nt)<=1 else 0.
    cursor=nt+1;lam=row(cursor);g=np.zeros_like(src)
    if a.work.exists():
        with np.load(a.work,allow_pickle=False) as z:
            if z['identity'].item()!=ident:raise ValueError('adjoint checkpoint identity mismatch')
            cursor=int(z['cursor']);lam=z['lam'].copy();g=z['g'].copy()
        if not 0<=cursor<=nt+1 or lam.shape!=(3,*dims) or g.shape!=src.shape or not np.isfinite(lam).all() or not np.isfinite(g).all():raise ValueError('bad reverse checkpoint')
    start=time.monotonic();initial=cursor
    def save():
        a.work.parent.mkdir(parents=True,exist_ok=True);tmp=a.work.with_suffix('.tmp')
        with tmp.open('wb') as f:np.savez(f,identity=ident,cursor=cursor,lam=lam,g=g);f.flush();os.fsync(f.fileno())
        os.replace(tmp,a.work)
    while cursor:
        i=cursor-1;lam,dg=reverse_rk(lam,T0+i*dt,dt,coeff,trans,dy);g+=dg;lam+=row(i);cursor=i
        elapsed=time.monotonic()-start
        if cursor%16==0 or cursor==0 or elapsed>=a.budget:
            save();rate=(initial-cursor)/max(elapsed,1e-9)
            print('reverse remaining',cursor,'rate',rate,'ETA_s',cursor/max(rate,1e-9),flush=True)
        if cursor and elapsed>=a.budget:return 75
    # Original zero initial state, one source shape with time envelope.
    actual=float(np.sum(g*src));key=a.place+'_mode_'+('intrinsic_4D' if kind.startswith('E4') else 'projected_5D')+'_electric_Weyl'+('_tangent' if kind.endswith('_tangent') else '')
    expected=float(rec[key][mode]);absolute=float(np.sum(abs(g*src)))
    err=abs(actual-expected);scale=max(absolute,abs(expected),1e-300)
    if err>1e-7*scale+1e-12:raise ValueError(('producer dual parity refusal',actual,expected,err,scale))
    u=np.arange(nr)*dr;V=np.stack([((u+dr/2)**d-np.maximum(u-dr/2,0)**d)/d for d in DIMS])
    dual=float(np.sqrt(np.sum(g*g/V)))
    result=dict(status='finite mode3 source dual parity; continuum OPEN',actual=actual,expected=expected,absolute_contributions=absolute,roundoff_disagreement=err,weighted_L2_dual_norm=dual,source_sha256=sha(src),identity=ident)
    if a.residual:
        with np.load(a.residual,allow_pickle=False) as z:
            if z['source_sha256'].item()!=sha(src):raise ValueError('residual base source mismatch')
            e=z['residual'].copy()
        if e.shape!=src.shape or np.any(e[:,-1]) or not np.isfinite(e).all():raise ValueError('invalid source residual')
        result.update(signed_residual_response=float(np.sum(g*e)),absolute_residual_bound=float(np.sum(abs(g*e))),weighted_L2_residual_bound=dual*float(np.sqrt(np.sum(V*e*e))))
    print(json.dumps(result,sort_keys=True));return 0


def main():
    p=argparse.ArgumentParser();p.add_argument('--production-json',type=Path);p.add_argument('--checkpoint',type=Path);p.add_argument('--sidecar',type=Path);p.add_argument('--work',type=Path);p.add_argument('--budget',type=float,default=45.);p.add_argument('--place',choices=('receiver','far'),default='receiver');p.add_argument('--mode',type=int,choices=(0,1,2),default=0);p.add_argument('--kind',choices=('E4','E5','E4_tangent','E5_tangent'),default='E4');p.add_argument('--residual',type=Path);a=p.parse_args()
    if a.production_json:
        if not (a.checkpoint and a.sidecar and a.work and 0<a.budget<90):p.error('production needs checkpoint, sidecar, work and budget <90')
        return production(a)
    weak_trace();algebra();return 0

if __name__=='__main__':raise SystemExit(main())
