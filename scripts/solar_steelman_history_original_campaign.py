"""Local original-history composition, reusing existing certificate owners.

Trusted local pickle checkpoints ONLY. Raw traces are approximants, not
authority. Recompute defects and accumulate disjoint column errors. Cache
only locally generated progress tied to checkpoint, trace and source hashes.
No CI; no physical promotion.
"""
import argparse,hashlib,json,pickle,signal,time,sys
from pathlib import Path
import numpy as np
import sympy as S
from solar_steelman_history_dense_decode import q
from solar_steelman_history_local_digest import digest
from solar_steelman_history_clock import aggregate as add_errors
from solar_steelman_history_nominal_exact import nominal
from solar_steelman_history_indexed_derivative import partitioned
from solar_steelman_history_acceptance import leaf,complete
from solar_steelman_history_endpoint_partition import row,assemble
from solar_steelman_history_local_growth import construct as growth
from solar_steelman_history_trace_certificate import certify
from solar_steelman_history_model_tube import same_horizon_tube

def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def encode(x):
    if isinstance(x,dict):return {k:encode(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [encode(v) for v in x]
    if isinstance(x,(str,bool,int)) or x is None:return x
    return str(x)

def save(path,obj):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(encode(obj),sort_keys=True,indent=2)+'\n')
    tmp.replace(path)

def read(path,key):
    if not path.exists():return None
    obj=json.loads(path.read_text())
    if obj['key']!=key:raise ValueError(('checkpoint identity mismatch',str(path)))
    return obj['value']

def record(path,key,value):save(path,dict(key=key,value=value))

def layout(pairs,d,n):
    """Read immutable binary64 artifacts, refuse missing or duplicate columns."""
    blocks=[];common=None
    for block,trace in pairs:
        with np.load(block,allow_pickle=False) as f,np.load(trace,allow_pickle=False) as t:
            lo,hi=int(f['start']),int(f['stop'])
            delay=q(f['delay']);knots=int(f['knots'])
            grid=tuple(q(v) for v in t['grid'])
            clock=q(t['times'][-1,1]);tol=q(f['tol'])
            size=d+n*knots
            sig=(delay,knots,grid,clock,tol)
            if common is None:common=sig
            if sig!=common or not (0<=lo<hi<=size and knots>=2 and delay>0):
                raise ValueError('inconsistent trace carrier')
            if (int(t['start']),int(t['stop']),int(t['d']),int(t['n']),int(t['knots']),q(t['delay']),q(t['tol']))!=(lo,hi,d,n,knots,delay,tol):
                raise ValueError('trace/block identity mismatch')
            if len(grid)!=knots+1 or grid[0]!=-2*delay or grid[-1]!=0 or any(v<=u for u,v in zip(grid,grid[1:])):
                raise ValueError('invalid history grid')
            M=f['M'].copy()
            if M.shape!=(size,hi-lo) or not np.isfinite(M).all():raise ValueError('invalid block')
            if t['past'].shape!=(knots+1,n,hi-lo) or not np.isfinite(t['past']).all():
                raise ValueError('invalid initial history')
            blocks.append((lo,hi,block,trace,M))
    if not blocks:raise ValueError('no original trace blocks')
    blocks.sort(key=lambda b:b[0]);cursor=0
    for lo,hi,*_ in blocks:
        if lo!=cursor:raise ValueError('column coverage gap/overlap')
        cursor=hi
    if cursor!=size:raise ValueError('incomplete column coverage')
    return common,blocks

def combine(blocks,certificates,clock,spacing):
    if len(blocks)!=len(certificates):raise ValueError('missing defect certificate')
    rows=[]
    for (lo,hi,*_),z in zip(blocks,certificates):
        if (z['start'],z['stop'])!=(lo,hi) or (S.Rational(z['T']),S.Rational(z['delay']))!=clock or S.Rational(z['spacing'])!=spacing:
            raise ValueError('defect receipt carrier mismatch')
        rows.append((lo,hi,S.Rational(z['state_matrix_error']),S.Rational(z['history_matrix_error'])))
    M=np.column_stack([b[-1] for b in blocks])
    return dict(clock=clock,spacing=spacing,matrix=M.tolist(),errors=add_errors(rows,M.shape[0]))

def sparse_packet(M):
    return dict(rows=M.rows,cols=M.cols,entries=[[i,j,str(v)] for (i,j),v in M.todok().items()])

def sparse_unpack(obj):
    return S.MutableSparseMatrix(obj['rows'],obj['cols'],{(i,j):S.Rational(v) for i,j,v in obj['entries']})

def run(args):
    work=Path(args.work);work.mkdir(parents=True,exist_ok=True)
    sources={p.name:sha(p) for p in sorted(Path(__file__).resolve().parent.glob('solar_*.py'))}
    key=dict(metric=sha(args.metric),mediator=sha(args.mediator),sources=sources,degree=args.degree,
             norm=args.norm,energy_scale=args.energy_scale,scale_candidates=args.scale_candidates,
             direct_coefficients=args.direct_coefficients)
    with open(args.metric,'rb') as f:m=pickle.load(f)
    with open(args.mediator,'rb') as f:a=pickle.load(f)
    n=len(a['models']);d=m['d']['M'].rows+m['d']['N'].rows+m['H'].rows+32+5*n+4
    if (n,d)!=(48,599):raise ValueError('not original dimension')
    start=time.monotonic();done=0;total=0
    def progress(label):
        nonlocal done
        done+=1;elapsed=time.monotonic()-start
        print(label,'progress',f'{done}/{total}','tasks/s',done/max(elapsed,1e-9),
              'ETA_s',elapsed/done*max(0,total-done),flush=True)
    # Each stage is independently resumable. Never use an unsigned external
    # certificate or treat a timeout as a negative theorem.
    identities=work/'identities';identities.mkdir(exist_ok=True)
    def identity_cache(name,fn):
        path=identities/(name+'.json');z=read(path,key)
        if z is None:z=fn();record(path,key,z)
        return z
    from solar_steelman_history_matrix_enclosure import configure_inverse_cache
    configure_inverse_cache(identity_cache)
    def ip(label):
        t=time.monotonic()
        def report(done,total):
            elapsed=time.monotonic()-t
            print(label,f'{done}/{total}','pieces/s',done/max(elapsed,1e-9),
                  'ETA_s',elapsed/done*(total-done),flush=True)
        return report
    nominal_result=identity_cache('nominal-complete',lambda:nominal(m,a,identity_cache,ip('nominal')))
    def build_leaf():
        Q,L=leaf(m,a)
        return [sparse_packet(Q),sparse_packet(L)]
    Q,L=map(sparse_unpack,identity_cache('leaf',build_leaf))
    if Q.cols!=451 or L*Q!=S.eye(Q.cols):raise ValueError('original leaf mismatch')
    indexed_result=identity_cache('indexed-complete',lambda:partitioned(m,a,Q,L,identity_cache,ip('indexed')))
    if indexed_result['parts']!=n+1 or indexed_result['faces']!=n-1:raise ValueError('original indexed coverage')
    rows={}
    for k in range(n):
        z=identity_cache('endpoint-'+str(k),lambda k=k:encode(row(m,a,k)))
        rows[k]={name:(v if name=='cell' else S.sympify(v)) for name,v in z.items()}
    R,r=assemble(m,a,rows)
    from solar_steelman_nonlinear_history_quotient import structural_identities
    identity_cache('nonlinear-quotient',lambda:bool(structural_identities()))
    print('nominal, indexed, leaf and endpoint identities complete',flush=True)
    if args.stage=='identities':return
    if args.produce:
        from solar_steelman_history_trace_producer import original
        args.pair=original(m,a,args.metric,args.mediator,Path(args.produce),args.delay,args.knots,
                           args.columns,args.tol,args.fraction,args.slabs)
        if args.pair is None:raise SystemExit(75)
    if args.pairs_file:
        if args.pair:raise ValueError('choose one trace source')
        args.pair=json.loads(Path(args.pairs_file).read_text())
    if not args.pair:raise ValueError('supply all return block/trace pairs')
    (delay,knots,grid,T,tol),blocks=layout(args.pair,d,n)
    spacing=max(v-u for u,v in zip(grid,grid[1:]))
    common=dict(key,delay=str(delay),T=str(T),grid=list(map(str,grid)))
    total=len(blocks)+3
    trace_manifest=[dict(start=lo,stop=hi,block=digest(b,work/'digests'),trace=digest(t,work/'digests')) for lo,hi,b,t,_ in blocks]
    metric=None
    if args.norm=='energy':
        from solar_steelman_history_energy_bridge import original
        def cached(name,fn):
            path=work/('metric-'+name+'.json');z=read(path,key)
            if z is None:z=fn();record(path,key,z)
            return z
        metric=original(m,a,1 if args.energy_scale=='auto' else S.Rational(args.energy_scale),cached=cached)
        print('energy block',metric.n,'norm transfers',metric.up,metric.down,flush=True)
    bank=None
    if not args.direct_coefficients:
        from solar_steelman_history_phase_bank import PhaseBank
        phase_dir=work/'phase-bank';phase_dir.mkdir(exist_ok=True)
        bank_key=dict(key,delay=str(delay),T=str(T))
        def phase_cache(name,fn):
            path=phase_dir/(name+'.json');z=read(path,bank_key)
            if z is None:z=fn();record(path,bank_key,z)
            return z
        phase_start=time.monotonic();phase_done=0
        def phase_progress(j,k):
            nonlocal phase_done
            phase_done+=1;elapsed=time.monotonic()-phase_start
            print('phase',j,'cell',k,'cells/s',phase_done/max(elapsed,1e-9),
                  'phase_progress',f'{j+1}/{bank.count}','cell_progress',f'{k+2}/{n+1}',
                  'phase_cell_ETA_s',elapsed/phase_done*(n-1-k),flush=True)
        bank=PhaseBank(m,a,delay,T,args.degree,phase_cache,phase_progress)
    scale_result=None
    if args.energy_scale=='auto':
        from solar_steelman_history_scale_screen import screen
        scale_path=work/'scale-screen.json';scale_result=read(scale_path,common)
        if scale_result is None:
            scale_result=screen(bank,metric,args.scale_candidates,phase_cache,ip('scale-screen'))
            record(scale_path,common,scale_result)
        metric=metric.rescaled(S.Rational(scale_result['selected']))
        print('selected fixed energy scale',metric.scale,flush=True)
    path=work/'local-growth.json';priorpath=work/'local-growth-progress.json'
    local=read(path,common)
    if local is None:
        prior=read(priorpath,common) or []
        local=growth(m,a,delay,T,args.degree,
                     prior=[tuple(map(S.Rational,r)) for r in prior],
                     checkpoint=lambda z:record(priorpath,common,z),limit=args.slabs,metric=metric,bank=bank)
        if local is None:
            print('growth checkpointed; continue',flush=True);raise SystemExit(75)
        record(path,common,local)
    local={k:([tuple(map(S.Rational,r)) for r in v] if k in ('slabs','weighted_slabs') else S.Rational(v)) for k,v in local.items()}
    progress('whole-period growth')
    certs=[]
    for lo,hi,block,trace,_ in blocks:
        bkey=dict(common,block=trace_manifest[len(certs)]['block'],trace=trace_manifest[len(certs)]['trace'])
        p=work/f'trace-{lo}-{hi}.json';pp=work/f'trace-{lo}-{hi}-progress.json'
        z=read(p,bkey)
        if z is None:
            prior=read(pp,bkey) or []
            z=certify(m,a,trace,args.degree,block_path=block,
                      prior=[tuple(map(S.Rational,r)) for r in prior],
                      checkpoint=lambda rows:record(pp,bkey,rows),limit=args.slabs,metric=metric,bank=bank)
            if z is None:
                print('trace checkpointed',lo,hi,flush=True);raise SystemExit(75)
            record(p,bkey,z)
        certs.append(z);progress(f'trace {lo}:{hi}')
    agg=combine(blocks,certs,(T,delay),spacing)
    # Exact leaf and endpoint were paid before numerical proposal.
    progress('exact leaf and endpoint')
    builder=None
    if args.power_mode=='dyadic':
        from solar_steelman_history_checkpointed_power import checkpointed_profile
        pk=dict(common,bits=args.power_bits,rows=args.power_rows,
                blocks=trace_manifest)
        # JSON-normalized identity avoids tuple/list mismatch on resume.
        pk=encode(pk)
        powerdir=work/'powers';powerdir.mkdir(exist_ok=True)
        def cache(name,fn):
            path=powerdir/(name+'.json');z=read(path,pk)
            if z is None:z=fn();record(path,pk,z)
            return z
        pstart=time.monotonic()
        def power_progress(done,total,name):
            elapsed=time.monotonic()-pstart
            print('power',name,f'{done}/{total}','rowslices/s',done/max(elapsed,1e-9),
                  'ETA_s',elapsed/done*(total-done),flush=True)
        def builder(M,U,V,J,p,endpoint_majorant):
            return checkpointed_profile(M,U,V,J,p,endpoint_majorant,cache,
                                        args.power_rows,args.power_bits,power_progress)
    linear=complete(agg,dict(Q=Q,L=L,R=R,R_bound=r),None,knots,args.power,
                    local=local,power_profile=True,power_builder=builder)
    result=dict(status='NORMALIZED_MODEL_LINEAR_COMPARISON',linear=linear,
                model_key=common,nominal=nominal_result,indexed=indexed_result,
                scale_screen=scale_result,trace_manifest=trace_manifest,physical_admission=False)
    # Persist the complete linear budget before attempting the nonlinear
    # stage, so a nonlinear timeout cannot erase the paid return witness.
    save(work/'linear-endpoint.json',result)
    if linear['contracting'] and not args.linear_only:
        result['tube']=same_horizon_tube(m,a,linear,local,
            None if args.radius is None else S.Rational(args.radius),
            None if args.ambient_cap is None else S.Rational(args.ambient_cap))
        if result['tube']['admitted']:
            result['status']='CONDITIONAL_NORMALIZED_MODEL_NONLINEAR_CONTRACTION'
        else:result['status']='NORMALIZED_MODEL_NONLINEAR_SUFFICIENT_BOUND_NOT_MET'
    elif not linear['contracting']:result['status']='NORMALIZED_MODEL_LINEAR_SUFFICIENT_BOUND_NOT_MET'
    save(work/'endpoint.json',result)
    if linear['contracting'] and ('tube' not in result or result['tube']['admitted']) and args.formal_export:
        from solar_steelman_history_formal_export import export
        receipt=export(work/'endpoint.json',args.formal_export,args.formal_bits)
        save(work/'formal-export.json',receipt)
    progress('power and tube')
    print('RESULT',result['status'],'strict',linear['contracting'],flush=True)
    if not linear['contracting'] or ('tube' in result and not result['tube']['admitted']):
        raise SystemExit(2)

def fixture():
    M=np.eye(2)
    blocks=[(0,1,None,None,M[:,:1]),(1,2,None,None,M[:,1:])]
    def z(i):return dict(start=i,stop=i+1,T=3,delay=1,spacing=1,state_matrix_error='1/10',history_matrix_error='1/20')
    a=combine(blocks,[z(0),z(1)],(3,1),1)
    assert a['errors']['state']==S.Rational(1,5) and a['errors']['history']==S.Rational(1,10)
    try:combine(blocks,[z(1),z(0)],(3,1),1)
    except ValueError:pass
    else:raise AssertionError('wrong column receipt admitted')
    print('PASS exact block coverage/error composition controls')

def main():
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    p=argparse.ArgumentParser()
    p.add_argument('--norm',choices=('energy','ambient'),default='energy')
    p.add_argument('--energy-scale',default='1')
    p.add_argument('--scale-candidates',nargs='+',default=['1/64','1/16','1/4','1','4','16','64'])
    p.add_argument('--direct-coefficients',action='store_true')
    p.add_argument('--metric');p.add_argument('--mediator');p.add_argument('--work')
    p.add_argument('--stage',choices=('identities','endpoint'),default='endpoint')
    p.add_argument('--pair',nargs=2,action='append',metavar=('BLOCK','TRACE'))
    p.add_argument('--pairs-file');p.add_argument('--produce')
    p.add_argument('--delay',type=float,default=.01);p.add_argument('--knots',type=int,default=4)
    p.add_argument('--columns',type=int,default=1);p.add_argument('--tol',type=float,default=1e-8)
    p.add_argument('--fraction',type=float,default=.5)
    p.add_argument('--degree',type=int,default=8);p.add_argument('--power',type=int,default=2)
    p.add_argument('--power-mode',choices=('dyadic','exact'),default='dyadic')
    p.add_argument('--power-bits',type=int,default=48);p.add_argument('--power-rows',type=int,default=8)
    p.add_argument('--slabs',type=int,default=1);p.add_argument('--seconds',type=int,default=90)
    p.add_argument('--radius');p.add_argument('--ambient-cap');p.add_argument('--linear-only',action='store_true')
    p.add_argument('--formal-export');p.add_argument('--formal-bits',type=int,default=48)
    a=p.parse_args()
    if not any((a.metric,a.mediator,a.work)):fixture();return
    if not all((a.metric,a.mediator,a.work)) or not 1<=a.seconds<=90 or min(a.slabs,a.degree,a.power)<1:
        p.error('checkpoint arguments and positive limits required')
    if sum(bool(v) for v in (a.pair,a.pairs_file,a.produce))>1:p.error('choose one trace source')
    if a.energy_scale=='auto' and (a.norm!='energy' or a.direct_coefficients):p.error('auto scale needs energy norm and phase bank')
    if not 8<=a.power_bits<=256 or a.power_rows<1:p.error('invalid power partition')
    if a.radius is not None and a.ambient_cap is None:p.error('explicit radius requires explicit cap')
    def stop(*_):raise TimeoutError('bounded local slice; committed checkpoints retained')
    signal.signal(signal.SIGALRM,stop);signal.alarm(a.seconds)
    try:run(a)
    except TimeoutError as e:print(str(e),flush=True);raise SystemExit(75)
    finally:signal.alarm(0)
if __name__=='__main__':main()
