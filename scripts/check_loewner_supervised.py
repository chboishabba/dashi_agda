"""JMD/DASHI bounded POSIX worker for actual history/inverse/consumer owners.
Trusted typed Python callers only; not a sandbox or cgroup supervisor.
"""
import math
import multiprocessing as mp
import os
import pickle
import resource
import signal
import tempfile
import time
from pathlib import Path


def dispatch(kind,*args,**kwargs):
    if kind=='inverse':
        from check_loewner_constructive_consumer import reconstruct_refined
        return reconstruct_refined(*args,**kwargs)
    if kind=='inverse-fair':
        from check_loewner_constructive_consumer import reconstruct_fair
        return reconstruct_fair(*args,**kwargs)
    if kind=='chart-history':
        from check_loewner_chart_history import decide_chart
        return decide_chart(*args,**kwargs)
    if kind=='physical-history':
        from check_loewner_chart_admission import validate,admitted_algebraic
        from check_loewner_algebraic_phase import boundary_roots,chart_factors,sg
        from check_loewner_global_row_rank import decide
        drivers,x,y=args
        drivers=validate(drivers);x,y=admitted_algebraic(x),admitted_algebraic(y)
        import sympy as S
        if any(sg(S.simplify(1-z*S.conjugate(z)))<=0 for z in (x,y)):
            raise ValueError('physical open-disk admission')
        return decide(drivers,chart_factors(drivers,boundary_roots(drivers)),x,y,**kwargs)
    if kind=='history-metric':
        from check_loewner_chart_admission import validate,chart_coefficients
        from check_loewner_history_metric import compare_balls
        drivers,left,right,tolerance=args
        drivers=validate(drivers)
        N=kwargs.pop('N',64);bits=kwargs.pop('bits',192)
        if not isinstance(N,int) or not 2<=N<=512 or not isinstance(bits,int) or not 64<=bits<=2048:
            raise ValueError('metric coefficient budget')
        A,h=chart_coefficients(drivers,N,bits)
        result=compare_balls(A,h,left,right,tolerance,**kwargs)
        return result['status'],result
    if kind=='cost-plan':
        from check_loewner_constructive_consumer import plan
        result=plan(*args,**kwargs)
        return ('retain',None) if result is None else ('plan',result)
    raise ValueError('unsupported operation')


def worker(path,fn,args,kwargs,memory_bytes,cpu_seconds,receipt_bytes):
    try:
        os.setsid()
        resource.setrlimit(resource.RLIMIT_AS,(memory_bytes,memory_bytes))
        resource.setrlimit(resource.RLIMIT_CPU,(cpu_seconds,cpu_seconds+1))
        try:result=fn(*args,**kwargs)
        except ValueError as e:result=('invalid',str(e)[:256])
        except MemoryError:result=('unknown','address-space budget')
        except Exception as e:result=('unknown','backend error: '+type(e).__name__)
        data=pickle.dumps(result,protocol=4)
        if len(data)>receipt_bytes:data=pickle.dumps(('unknown','receipt budget'),protocol=4)
        if len(data)>receipt_bytes:return
        tmp=path+'.tmp';Path(tmp).write_bytes(data);os.replace(tmp,path)
    except Exception:
        # A failure in resource setup or receipt production cannot admit data.
        return


def signal_worker(p,sig):
    if not p.is_alive():return
    try:
        if os.getpgid(p.pid)==p.pid:os.killpg(p.pid,sig)
        else:os.kill(p.pid,sig)
    except ProcessLookupError:pass


def bounded_call(fn,args=(),kwargs=None,seconds=30,memory_mb=1024,receipt_bytes=2**20):
    if (not isinstance(seconds,(int,float)) or not math.isfinite(seconds) or seconds<=0
        or not isinstance(memory_mb,int) or memory_mb<64 or not isinstance(receipt_bytes,int) or receipt_bytes<256):
        return 'invalid','worker budget'
    ctx=mp.get_context('spawn');deadline=time.monotonic()+seconds
    with tempfile.TemporaryDirectory(prefix='dashi-loewner-') as root:
        path=str(Path(root)/'receipt')
        p=ctx.Process(target=worker,args=(path,fn,args,kwargs or {},memory_mb*2**20,max(1,math.ceil(seconds)),receipt_bytes))
        p.daemon=True
        try:
            p.start()
        except Exception as e:
            return 'unknown','worker start: '+type(e).__name__
        p.join(max(0,deadline-time.monotonic()))
        if p.is_alive():
            signal_worker(p,signal.SIGTERM);p.join(.15)
            if p.is_alive():signal_worker(p,signal.SIGKILL);p.join(.25)
            if p.is_alive():return 'unknown','wall budget; worker not reaped'
            p.close();return 'unknown','wall budget'
        p.close()
        if time.monotonic()>deadline:return 'unknown','wall budget'
        if not Path(path).is_file() or Path(path).stat().st_size>receipt_bytes:
            return 'unknown','worker exited without bounded receipt'
        try:return pickle.loads(Path(path).read_bytes()) # only trusted own child
        except Exception:return 'unknown','invalid worker receipt'


def supervised(kind,*args,seconds=30,memory_mb=1024,receipt_bytes=2**20,**kwargs):
    if kind not in ('inverse','inverse-fair','chart-history','physical-history','history-metric','cost-plan'):
        return 'invalid','unsupported operation'
    return bounded_call(dispatch,(kind,)+args,kwargs,seconds,memory_mb,receipt_bytes)


def fixture(mode):
    if mode=='memory':return bytes(128*2**20)
    if mode=='sleep':time.sleep(4);return 'late',None
    if mode=='large':return 'ok',bytes(2048)
    if mode=='crash':os._exit(7)
    if mode=='invalid':raise ValueError('test invalid')
    return 'ok',mode


def main():
    assert bounded_call(fixture,('normal',),seconds=5)==('ok','normal')
    assert bounded_call(fixture,('memory',),seconds=5,memory_mb=64)==('unknown','address-space budget')
    assert bounded_call(fixture,('sleep',),seconds=.1)[0]=='unknown'
    assert bounded_call(fixture,('large',),seconds=5,receipt_bytes=256)==('unknown','receipt budget')
    assert bounded_call(fixture,('crash',),seconds=5)[0]=='unknown'
    assert bounded_call(fixture,('invalid',),seconds=5)[0]=='invalid'
    assert supervised('bad')[0]=='invalid'
    assert supervised('cost-plan',[(0,0),(1,1)],[(1,[(0,0),(1,1)])],0,seconds=5)[0]=='plan'
    import sympy as S
    from fractions import Fraction as Q
    from check_loewner_chart_admission import Ball
    D=[(S.S.One,S.S.One)]
    w=Ball((Q(1,128),Q(1,512)),Q(1,2**48));v=Ball((w.c[0],-w.c[1]),w.e)
    result=supervised('history-metric',D,w,v,Q(1,1000),N=32,bits=128,budget=17,seconds=10)
    assert result[0]=='within-tolerance',result[0]
    assert supervised('inverse-fair',D,S.S.Zero,Q(1,10**6),max_levels=1,seconds=10)[0]=='inside'
    assert supervised('inverse-fair',D,S.Rational(1,8),max_levels=None,seconds=.01)[0]=='unknown'
    print('PASS 11 worker controls including actual metric and fair inverse dispatch')
if __name__=='__main__':main()
