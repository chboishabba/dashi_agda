"""Local exact proof-owner fixture campaign for Filsinger P0 maximum cut.
No GitHub CI, 90 second per owner, commit resulting JSON receipt separately.
A fixture PASS is only arithmetic/template acceptance, NOT distributed proof,
Agda/Lean kernel acceptance, full delayed contraction or physical evidence.
"""
import argparse,hashlib,json,subprocess,sys,time
from pathlib import Path

OWNERS=(
    'solar_steelman_history_weighted_reverse_cut.py',
    'solar_steelman_history_modular_observability.py',
    'solar_steelman_history_fixed_clock_jet.py',
    'solar_steelman_history_observation_gram_weld.py',
    'solar_steelman_history_observation_energy_weld.py',
    'solar_steelman_history_delay_observation_weld.py',
    'solar_steelman_history_tangent_template_exact.py',
    'solar_steelman_paid_material_damping_weld.py',
    'solar_steelman_nonlinear_history_quotient.py',
    'solar_steelman_history_power_profile.py',
    'solar_steelman_history_indexed_derivative.py',
    'solar_steelman_history_multiperiod_tube.py',
    'solar_steelman_history_model_tube.py',
    'solar_steelman_history_nominal_exact.py',
    'solar_steelman_history_original_campaign.py',
    'solar_steelman_history_energy_bridge.py',
    'solar_steelman_history_scale_screen.py',
    'solar_steelman_history_formal_export.py',
    'solar_steelman_history_local_digest.py',
    'solar_steelman_history_checkpointed_power.py',
    'solar_steelman_history_trace_producer.py',
    'solar_steelman_history_phase_bank.py',
    'solar_steelman_history_trace_certificate.py',
    'solar_steelman_history_acceptance.py',
    'solar_steelman_history_dense_decode.py',
    'solar_steelman_history_local_growth.py',
    'check_solar_steelman_history_real_core_energy.py',
)
ROOT=Path(__file__).resolve().parent

def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()

def run(max_seconds=90):
    results=[]
    for name in OWNERS:
        path=ROOT/name
        if not path.is_file():raise FileNotFoundError(str(path))
        start=time.monotonic()
        try:
            z=subprocess.run((sys.executable,str(path)),cwd=str(ROOT),
                             capture_output=True,text=True,timeout=max_seconds,
                             check=False)
            result=dict(owner=name,sha256=digest(path),exit_code=z.returncode,
                        elapsed_seconds=round(time.monotonic()-start,3),
                        stdout=z.stdout,stderr=z.stderr,status='PASS' if z.returncode==0 else 'FAIL')
        except subprocess.TimeoutExpired:
            result=dict(owner=name,sha256=digest(path),exit_code=None,
                        elapsed_seconds=round(time.monotonic()-start,3),
                        status='TIMEOUT')
        results.append(result)
        elapsed=sum(r['elapsed_seconds'] for r in results)
        done=len(results);remaining=len(OWNERS)-done
        print(result['status'],name,'seconds',result['elapsed_seconds'],
              'progress',f'{done}/{len(OWNERS)}','owners/s',round(done/max(elapsed,1e-9),3),
              'ETA_s',round(elapsed/done*remaining,2),flush=True)
    return dict(status='FIXTURE_PASS_ONLY' if all(r['status']=='PASS' for r in results)
                else 'INCOMPLETE_OR_FAILED_FIXTURE',
                generated='local runtime, not an external proof service',
                per_owner_timeout_seconds=max_seconds,
                results=results,
                outstanding=['Full 599D original derivative identity','full 2pi coefficient and trace',
                             'optional full-history signed-loss Gram if energy route',
                             'delayed history signed work and strict return',
                             'same-horizon nonlinear chart and actual Hessian/tube witnesses','same-original empirical source/field/pin admission'])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',required=True)
    p.add_argument('--timeout',type=int,default=90)
    a=p.parse_args()
    if not 1<=a.timeout<=90:raise ValueError('90-second maximum per owner')
    obj=run(a.timeout);out=Path(a.out)
    tmp=out.with_suffix(out.suffix+'.tmp')
    tmp.write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    tmp.replace(out)
    if obj['status']!='FIXTURE_PASS_ONLY':sys.exit(1)
if __name__=='__main__':main()
