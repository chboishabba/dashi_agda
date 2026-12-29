"""Local coarse original-path campaign; never CI, no invented receipts.

Each subprocess capped at 90 seconds. Resume from content-checked completed
jobs and the F8 producer's atomic checkpoints. A timeout is not acceptance.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parent
def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def atomic(p,data):
    tmp=p.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n')
    tmp.replace(p)

def fingerprint():
    # Includes donor/dependency edits, not just the invoked script.
    h=hashlib.sha256()
    for p in sorted(ROOT.rglob('*.py')):
        h.update(str(p.relative_to(ROOT)).encode()+b'\0'+sha(p).encode()+b'\0')
    return h.hexdigest()

def jobs(work):
    hist='check_engineered_gravity_original_history_receiver.py'
    tov='check_tov_original_full_moving_trace.py'
    f8='check_f8_original_retarded_all_sector.py'
    rows=[]
    for lane in ('G3','G4'):
        out=work/(lane+'.json')
        rows.append((lane,[hist,'--lane',lane,'--n','9','--R','.25','--steps','2','--dt','.002','--output',str(out)],
                     [out,out.with_suffix('.npz')],[]))
    for tag,n,steps,dt in [('tov128','128','2','.0001'),('tov256','256','4','.00005')]:
        out=work/(tag+'.json')
        rows.append((tag,[tov,'--n',n,'--steps',steps,'--dt',dt,'--output',str(out)],[out],[]))
    for tag,n,steps,dt in [('mass128','128','2','.0001'),('mass256','256','4','.00005')]:
        out=work/(tag+'.json')
        rows.append((tag,['check_tov_original_mass_flux_evolution.py','--n',n,'--steps',steps,'--dt',dt,'--output',str(out)],[out],[]))
    rows.append(('G4_exchange',['check_engineered_gravity_g4_history_exchange.py',str(work/'G4.json'),'--output',str(work/'G4_exchange.npz')],[work/'G4_exchange.npz'],['G4']))
    for tag,opts in [('f8_coarse',[]),('f8_fine',['--cells','256','--histories','8','--nodes','3',
                                                  '--normal-cells','16','--source-times','9','--dt','.0005'])]:
        fwork=work/tag
        rows.append((tag+'_source',[f8,'source','--work',str(fwork),*opts],[fwork/'source.npz'],[]))
        for phase,folder in [('zero-control','zero_'),('solve','response_')]:
            rows.append((tag+'_'+phase,[f8,phase,'--work',str(fwork),*opts],
                         [fwork/folder/('mode_%d.npz'%i) for i in range(3)],[tag+'_source']))
            for i in range(3):
                name=tag+'_wall_'+('zero_' if phase=='zero-control' else 'response_')+str(i)
                dest=fwork/(name+'.npz')
                rows.append((name,['check_f8_original_wall_geometry_history.py','--work',str(fwork),'--mode',str(i),'--output',str(dest)]+(['--zero'] if phase=='zero-control' else []),[dest],[tag+'_'+phase]))
        # Independent incoming-characteristic comparison, sharing original source.
        for zero,folder in [(True,'characteristic_zero'),(False,'characteristic_response')]:
            for i in range(3):
                name=tag+'_'+folder+'_'+str(i)
                dest=fwork/folder/('mode_%d.npz'%i)
                rows.append((name,['check_f8_original_characteristic_response.py','--work',str(fwork),'--mode',str(i),'--dt','.0005' if tag=='f8_fine' else '.001']+(['--zero'] if zero else []),[dest,dest.with_name('wall_'+dest.name)],[tag+'_source']))
    return rows

def validate(name,outputs):
    import numpy as np
    if not all(p.is_file() for p in outputs):raise ValueError('missing output')
    if name.startswith('tov'):
        d=json.loads(outputs[0].read_text())
        if len(d['rows'])!=6:raise ValueError('incomplete TOV trajectories')
        n=128 if name=='tov128' else 256
        steps=2 if n==128 else 4
        if any(len(x['history'])!=steps+1 or x['n']!=n for x in d['rows']):
            raise ValueError('incomplete TOV clocks')
    elif name.startswith('mass'):
        d=json.loads(outputs[0].read_text());n=128 if name=='mass128' else 256
        steps=2 if n==128 else 4
        if len(d['rows'])!=6 or d['config']['n']!=n or any(len(x['history'])!=steps+1 for x in d['rows']):
            raise ValueError('incomplete independent mass histories')
    elif name=='G4_exchange':
        with np.load(outputs[0],allow_pickle=False) as f:
            if len(f['t'])<3 or not all(np.isfinite(f[key]).all() for key in ('total_ward','em_equation_defect','fluid_exchange_defect','homogeneous_maxwell')):
                raise ValueError('incomplete G4 exchange')
    elif '_characteristic_' in name:
        with np.load(outputs[0],allow_pickle=False) as f,np.load(outputs[1],allow_pickle=False) as w:
            keys=('state','characteristic_state','harmonic','harmonic_linear','harmonic_quadratic','boundary','normal_jet_defect','outer_incoming','outer_outgoing','outer_field','outer_source')
            if not all(len(f[key])==len(f['t']) and np.isfinite(f[key]).all() for key in keys):raise ValueError('incomplete characteristic history')
            if len(f['t'])<4 or np.max(abs(f['outer_incoming']))!=0:raise ValueError('invalid incoming characteristic')
            np.testing.assert_allclose(f['harmonic'],f['harmonic_linear']+f['harmonic_quadratic'],rtol=1e-12,atol=1e-12)
            if not np.array_equal(f['t'],w['t']) or str(w['response_sha256'])!=sha(outputs[0]):raise ValueError('wall/history mismatch')
            wallkeys=('israel_defect','material_ward','ricci_normal','normal_einstein','label_intrinsic_tidal','clock_intrinsic_tidal','label_bulk_weyl','clock_bulk_weyl')
            if not all(len(w[key])==len(w['t']) and np.isfinite(w[key]).all() for key in wallkeys):raise ValueError('incomplete characteristic wall diagnostic')
            if '_characteristic_zero_' in name and (np.max(abs(f['state']))!=0 or any(np.max(abs(w[key]))!=0 for key in wallkeys)):raise ValueError('characteristic zero control nonzero')
    elif '_wall_' in name:
        with np.load(outputs[0],allow_pickle=False) as f:
            keys=('bulk_weyl_tetrad','intrinsic_weyl_tetrad','bulk_tidal','intrinsic_tidal','israel_defect','material_ward','ricci_normal','normal_einstein','geometric_codazzi_identity','geometric_gauss_identity','gauss_tensor_defect','label_boost','clock_boost','relative_boost','event_time_shift','event_label_shift','proper_time_rate_defect','label_bulk_riemann','label_intrinsic_riemann','clock_bulk_riemann','clock_intrinsic_riemann','label_bulk_weyl','label_intrinsic_weyl','clock_bulk_weyl','clock_intrinsic_weyl','label_bulk_tidal','label_intrinsic_tidal','clock_bulk_tidal','clock_intrinsic_tidal')
            if not all(len(f[key])==len(f['t']) and np.isfinite(f[key]).all() for key in keys):raise ValueError('wall diagnostic incomplete')
            if '_wall_zero_' in name and any(np.max(abs(f[key]))!=0 for key in keys):raise ValueError('wall zero control nonzero')
    elif name in ('G3','G4'):
        d=json.loads(outputs[0].read_text())
        if d['lane']!=name or d['history_sha256']!=sha(outputs[1]):raise ValueError('G3/G4 history mismatch')
        if len(d['clocks'])<2 or len(d['constraints'])!=len(d['clocks']):raise ValueError('missing history')
    else:
        for p in outputs:
            with np.load(p,allow_pickle=False) as f:
                if name.endswith('_source'):
                    if len(f['Q'])!=len(f['t']):raise ValueError('partial source')
                    if not all(len(f[key])==len(f['t']) and np.isfinite(f[key]).all() for key in ('Q','Q_reduced','gauge_quadratic','gauge_gradient','wall_bulk_weyl','wall_intrinsic_weyl','wall_matter_cross','wall_extrinsic')):raise ValueError('nonfinite/incomplete quadratic source')
                else:
                    if len(f['state'])!=len(f['t']):raise ValueError('partial response')
                    if not all(len(f[key])==len(f['t']) and np.isfinite(f[key]).all() for key in ('state','harmonic','harmonic_linear','harmonic_quadratic','boundary')):raise ValueError('nonfinite/incomplete quadratic response')
                    np.testing.assert_allclose(f['harmonic'],f['harmonic_linear']+f['harmonic_quadratic'],rtol=1e-12,atol=1e-12)
                    if name.endswith('zero-control') and np.max(abs(f['state']))!=0:
                        raise ValueError('zero response nonzero')
    return {str(p):sha(p) for p in outputs}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--work',type=Path,required=True)
    p.add_argument('--timeout',type=int,default=90)
    p.add_argument('--max-jobs',type=int,default=0)
    a=p.parse_args()
    if not 1<=a.timeout<=90 or a.max_jobs<0:p.error('timeout 1..90; nonnegative max-jobs')
    work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    receipt=work/'campaign.json';fp=fingerprint()
    rec=json.loads(receipt.read_text()) if receipt.exists() else dict(source_fingerprint=fp,jobs={})
    if rec['source_fingerprint']!=fp:raise ValueError('source changed; use new workdir')
    rec['scope']='local process execution and finite output completeness only; not formal/continuum/physical acceptance'
    rows=jobs(work);start=time.monotonic();attempts=0
    for idx,(name,argv,outputs,deps) in enumerate(rows,1):
        old=rec['jobs'].get(name,{})
        if old.get('status')=='EXECUTED_OUTPUT_COMPLETE':
            try:
                if validate(name,outputs)==old['output_sha256']:continue
            except Exception:pass
            raise ValueError(('completed output changed',name))
        if any(rec['jobs'].get(dep,{}).get('status')!='EXECUTED_OUTPUT_COMPLETE' for dep in deps):
            rec['jobs'][name]=dict(status='DEPENDENCY_NOT_COMPLETE',dependencies=deps)
            atomic(receipt,rec);continue
        if a.max_jobs and attempts>=a.max_jobs:break
        attempts+=1;ts=time.monotonic()
        log=work/(name+'.log')
        cmd=[sys.executable,'-u',str(ROOT/argv[0]),*argv[1:]]
        result=dict(status='RUNNING',argv=cmd,timeout=a.timeout,log=str(log))
        rec['jobs'][name]=result;atomic(receipt,rec)
        print('START',name,idx,'/',len(rows),flush=True)
        with log.open('wb') as f:
            try:
                proc=subprocess.run(cmd,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,
                                    timeout=a.timeout,check=False)
                result['exit_code']=proc.returncode
                if proc.returncode:
                    result['status']='EXECUTION_FAILED'
                else:
                    try:
                        result['output_sha256']=validate(name,outputs)
                        result['status']='EXECUTED_OUTPUT_COMPLETE'
                    except Exception as e:
                        result.update(status='OUTPUT_INCOMPLETE',error=str(e))
            except subprocess.TimeoutExpired:
                result['status']='TIMEOUT_RETRY_SAME_WORKDIR'
        result['elapsed_seconds']=time.monotonic()-ts;result['log_sha256']=sha(log)
        atomic(receipt,rec)
        done=sum(x.get('status')=='EXECUTED_OUTPUT_COMPLETE' for x in rec['jobs'].values())
        rate=attempts/max(time.monotonic()-start,1e-9)
        print(name,result['status'],'completed',done,'/',len(rows),
              'attempt rate',round(rate,3),'/s ETA (attempts)',round((len(rows)-done)/max(rate,1e-9),1),
              's; log',log,flush=True)
    done=sum(x.get('status')=='EXECUTED_OUTPUT_COMPLETE' for x in rec['jobs'].values())
    print('campaign outputs complete',done,'/',len(rows),'; no continuum or physical promotion',flush=True)
    return 0 if done==len(rows) else 1

if __name__=='__main__':raise SystemExit(main())
