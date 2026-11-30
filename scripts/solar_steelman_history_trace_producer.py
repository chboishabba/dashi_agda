"""Resumable method-of-steps trace producer for the original section.

The binary64 output is a proposal only; independent rational polynomial
defect replay supplies any subsequent certificate. Each causal slab is
written atomically; no previous completed slab is integrated again.
"""
import argparse,hashlib,json,math,pickle,signal,time
from pathlib import Path
from bisect import bisect_right
from fractions import Fraction
import numpy as np
import scipy
from solar_steelman_history_local_digest import digest
from scipy.integrate import solve_ivp

def sha(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
    return h.hexdigest()

def atomic_npz(path,**data):
    tmp=path.with_suffix('.tmp')
    with open(tmp,'wb') as f:np.savez(f,**data)
    tmp.replace(path)

def atomic_json(path,obj):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(obj,sort_keys=True,indent=2)+'\n')
    tmp.replace(path)

def sample(t,y,F,lo,hi):
    s=(t-lo)/(hi-lo);v=np.zeros_like(y)
    for i,f in enumerate(F[::-1]):
        v+=f;v*=s if i%2==0 else 1-s
    return v+y

def schedule(delay,T,fraction):
    if not (math.isfinite(delay) and math.isfinite(T) and 0<delay<T/2 and 0<fraction<=1):
        raise ValueError('invalid method of steps clock')
    step=Fraction.from_float(delay)*Fraction.from_float(fraction)
    end=Fraction.from_float(T);out=[0.]
    while out[-1]<T:
        exact=min(end,Fraction.from_float(out[-1])+step)
        hi=float(exact)
        if Fraction.from_float(hi)>exact:hi=math.nextafter(hi,-math.inf)
        if not out[-1]<hi:raise ValueError('unrepresentable step')
        out.append(hi)
    return out

def load_slab(path,lo,hi,width):
    with np.load(path,allow_pickle=False) as z:
        t,y,F,Y=(z[k] for k in ('times','y0','F','Y'))
    if (t.ndim!=2 or t.shape[1]!=2 or len(t)<1 or y.shape!=(len(t),width)
        or F.shape!=(len(t),7,width) or Y.shape!=(width,)
        or t[0,0]!=lo or t[-1,1]!=hi or not np.all(t[:,1]>t[:,0])
        or not np.array_equal(t[1:,0],t[:-1,1]) or not all(np.isfinite(v).all() for v in (t,y,F,Y))):
        raise ValueError(('invalid slab checkpoint',str(path)))
    return t,y,F,Y

def produce(mat,R,d,n,delay,knots,start,stop,tol,work,key,T=2*np.pi,fraction=0.5,limit=None,report=None):
    work=Path(work);work.mkdir(parents=True,exist_ok=True)
    size=d+n*knots;k=stop-start
    if not (knots>=2 and 0<=start<stop<=size and math.isfinite(tol) and tol>0):
        raise ValueError('invalid section block')
    grid=np.linspace(-2*delay,0,knots+1)
    basis=np.eye(size)[:,start:stop];Y=basis[:d].copy().ravel()
    past=np.concatenate((basis[d:].reshape(knots,n,k),(R(0)@Y.reshape(d,k))[None]),axis=0)
    bounds=schedule(delay,float(T),fraction);count=len(bounds)-1
    manifest=work/'identity.json'
    identity=dict(key=key,d=d,n=n,delay=float(delay).hex(),T=float(T).hex(),
                  knots=knots,start=start,stop=stop,tol=float(tol).hex(),fraction=float(fraction).hex())
    if manifest.exists():
        if json.loads(manifest.read_text())!=identity:raise ValueError('producer identity mismatch')
    else:atomic_json(manifest,identity)
    block=work/'block.npz';trace=work/'block_trace.npz';receipt=work/'complete.json'
    if receipt.exists():
        z=json.loads(receipt.read_text())
        if z!=dict(block=digest(block,work/'digests'),trace=digest(trace,work/'digests')):
            raise ValueError('published trace digest mismatch')
        return block,trace
    files=[work/f'slab-{i:06d}.npz' for i in range(count)]
    cursor=0
    while cursor<count and files[cursor].exists():cursor+=1
    if any(p.exists() for p in files[cursor:]):raise ValueError('noncontiguous slab checkpoint')
    # Only the two-delay window is needed to resume integration. Older
    # slabs stay on disk and are read once during final export.
    tail=[]
    if cursor:
        for j in range(cursor-1,-1,-1):
            if j<cursor-1 and bounds[j+1]<bounds[cursor]-2*delay:break
            ts,ys,fs,Yend=load_slab(files[j],bounds[j],bounds[j+1],d*k)
            if j==cursor-1:Y=Yend.copy()
            tail.insert(0,(ts,ys,fs))
    def hist(t):
        if t<=0:
            j=min(knots-1,max(0,np.searchsorted(grid,t,side='right')-1))
            alpha=(t-grid[j])/(grid[j+1]-grid[j])
            return (1-alpha)*past[j]+alpha*past[j+1]
        for ts,ys,fs in reversed(tail):
            eps=8*np.finfo(float).eps*max(1,abs(t))
            if ts[0,0]-eps<=t<=ts[-1,1]+eps:
                j=min(len(ts)-1,max(0,bisect_right(ts[:,0],t)-1))
                lo,hi=ts[j];x=sample(min(hi,max(lo,t)),ys[j],fs[j],lo,hi)
                return R(t)@x.reshape(d,k)
        raise ValueError(('causal history gap',t))
    def rhs(t,y):
        A,B,C=mat(t)
        return (A@y.reshape(d,k)+B@hist(t-delay)+C@hist(t-2*delay)).ravel()
    made=0
    for j in range(cursor,count):
        lo,hi=bounds[j:j+2]
        sol=solve_ivp(rhs,(lo,hi),Y,method='DOP853',rtol=tol,atol=tol*.01,dense_output=True)
        if not sol.success:raise RuntimeError(sol.message)
        pp=sol.sol.interpolants
        ts=np.array([[p.t_old,p.t] for p in pp]);ys=np.stack([p.y_old for p in pp]);fs=np.stack([p.F for p in pp])
        Y=sol.y[:,-1].copy()
        atomic_npz(files[j],times=ts,y0=ys,F=fs,Y=Y)
        load_slab(files[j],lo,hi,d*k)
        tail.append((ts,ys,fs))
        tail=[z for z in tail if z[0][-1,1]>=hi-2*delay]
        made+=1
        if report:report(j+1,count)
        if limit is not None and made>=limit and j+1<count:return None
    # Even after a crash during final assembly, the complete causal prefix
    # is retained. Existing verifier sees exactly its original NPZ contract.
    M=np.vstack((Y.reshape(d,k),*[hist(T+s) for s in grid[:-1]]))
    chunks=[load_slab(p,bounds[j],bounds[j+1],d*k) for j,p in enumerate(files)]
    atomic_npz(block,M=M,start=start,stop=stop,delay=delay,knots=knots,tol=tol)
    atomic_npz(trace,times=np.concatenate([z[0] for z in chunks]),
               y0=np.concatenate([z[1] for z in chunks]),F=np.concatenate([z[2] for z in chunks]),
               grid=grid,past=past,start=start,stop=stop,d=d,n=n,delay=delay,knots=knots,tol=tol)
    atomic_json(receipt,dict(block=digest(block,work/'digests'),trace=digest(trace,work/'digests')))
    return block,trace

def original(m,a,metric_path,mediator_path,work,delay,knots,columns,tol,fraction,limit=None):
    from solar_steelman_history_section import reduced
    mat,R,d,n,verify=reduced(m,a,delay)
    if (d,n)!=(599,48):raise ValueError('not original history dimensions')
    key=dict(metric=sha(metric_path),mediator=sha(mediator_path),
             sources={p.name:sha(p) for p in sorted(Path(__file__).resolve().parent.glob('solar_*.py'))},
             numpy=np.__version__,scipy=scipy.__version__)
    if columns<1:raise ValueError('positive column block required')
    size=d+n*knots;blocks=[];start_time=time.monotonic();new=0
    for lo in range(0,size,columns):
        hi=min(lo+columns,size)
        def progress(done,total):
            nonlocal new
            new+=1;elapsed=time.monotonic()-start_time;rate=new/max(elapsed,1e-9)
            print('trace',f'{lo}:{hi}',f'{done}/{total}','slabs/s',rate,
                  'block_ETA_s',(total-done)/rate,flush=True)
        result=produce(mat,R,d,n,delay,knots,lo,hi,tol,Path(work)/f'columns-{lo}-{hi}',key,
                       fraction=fraction,limit=limit,report=progress)
        if result is None:return None
        blocks.append(result)
        if limit is not None and new>=limit and hi<size:return None
    return blocks

def fixture():
    from tempfile import TemporaryDirectory
    from solar_steelman_history_dense_decode import read
    from fractions import Fraction as Q
    zero=np.zeros((1,1));mat=lambda t:(zero,zero,zero)
    R=lambda t:np.ones((1,1))
    with TemporaryDirectory() as p:
        args=(mat,R,1,1,.25,2,0,3,1e-8,Path(p),dict(fixture=True))
        assert produce(*args,T=1.,limit=1) is None
        block,trace=produce(*args,T=1.)
        with np.load(block,allow_pickle=False) as z:
            assert np.array_equal(z['M'],np.array([[1,0,0]]*3))
        assert list(read(trace))[-1][1]==1
        assert produce(*args,T=1.)==(block,trace)
        try:produce(*args,T=1.,fraction=.25)
        except ValueError:pass
        else:raise AssertionError('changed producer identity admitted')
    b=schedule(.01,2*np.pi,.5)
    assert all(Q.from_float(v)-Q.from_float(u)<=Q.from_float(.01) for u,v in zip(b,b[1:]))
    print('PASS resumable causal trace, exact decoder contract and identity refusal')

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--metric');p.add_argument('--mediator');p.add_argument('--work')
    p.add_argument('--delay',type=float,default=.01);p.add_argument('--knots',type=int,default=4)
    p.add_argument('--columns',type=int,default=1);p.add_argument('--tol',type=float,default=1e-8)
    p.add_argument('--fraction',type=float,default=.5);p.add_argument('--slabs',type=int,default=1)
    p.add_argument('--seconds',type=int,default=90)
    a=p.parse_args()
    if not any((a.metric,a.mediator,a.work)):fixture();return
    if not all((a.metric,a.mediator,a.work)) or not 1<=a.seconds<=90 or a.slabs<1:p.error('invalid bounded run')
    def stop(*_):raise TimeoutError('local trace slice')
    signal.signal(signal.SIGALRM,stop);signal.alarm(a.seconds)
    try:
        with open(a.metric,'rb') as f:m=pickle.load(f)
        with open(a.mediator,'rb') as f:b=pickle.load(f)
        result=original(m,b,a.metric,a.mediator,a.work,a.delay,a.knots,a.columns,a.tol,a.fraction,a.slabs)
        if result is None:raise SystemExit(75)
        atomic_json(Path(a.work)/'pairs.json',[[str(b),str(t)] for b,t in result])
    except TimeoutError:raise SystemExit(75)
    finally:signal.alarm(0)
if __name__=='__main__':main()
