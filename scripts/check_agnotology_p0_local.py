#!/usr/bin/env python3
"""Local fail-closed agnotology P0 acceptance; never launches CI."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
ROOT_MODULE = 'DASHI/EverythingAgnotology.agda'
SCRIPTS = (
    'check_agnotology_consumer_square.py',
    'check_agnotology_temporal_closure.py',
    'check_agnotology_situated_contestability.py',
    'check_agnotology_distributed_epistemic_audit.py',
    'check_agnotology_cybernetic_feedback.py',
    'check_agnotology_recursive_subsidiarity.py',
    'check_agnotology_situated_sheaf_interface.py',
    'check_agnotology_face_successor.py',
    'check_agnotology_admissible_face_trace.py',
    'check_agnotology_face_successor_matching.py',
    'check_agnotology_finite_future_subset.py',
    'agnotology_finite_quotient.py',
    'check_agnotology_native_certificate.py',
)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--output', required=True, type=Path)
    ap.add_argument('--timeout', type=int, default=90)
    ap.add_argument('--agda-timeout', type=int, default=90)
    ap.add_argument('--agda-include', action='append', default=[])
    ap.add_argument('--python-only', action='store_true')
    args = ap.parse_args()
    if not __debug__:
        ap.error('acceptance requires Python assertions enabled')
    if args.timeout <= 0 or args.agda_timeout <= 0:
        ap.error('positive timeouts required')
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    def git(*cmd):
        return subprocess.check_output(['git', *cmd], cwd=ROOT, text=True).strip()
    report = {'head': git('rev-parse','HEAD'), 'initial_status': git('status','--porcelain','--untracked-files=no'), 'checks': [], 'kernel': 'NOT_RUN'}
    def checkpoint():
        (out/'receipt.json.tmp').write_text(json.dumps(report, indent=2)+'\n')
        (out/'receipt.json.tmp').replace(out/'receipt.json')
    def run(name, command, timeout):
        begin = time.monotonic()
        log = out/(name+'.log')
        try:
            with log.open('wb') as f:
                p = subprocess.run(command, cwd=ROOT, stdout=f, stderr=subprocess.STDOUT, timeout=timeout)
            status = 'PASS' if p.returncode == 0 else 'FAIL'
            rc = p.returncode
        except subprocess.TimeoutExpired:
            status, rc = 'TIMEOUT', None
        except OSError:
            status, rc = 'UNAVAILABLE', None
        report['checks'].append({'name':name,'command':command,'status':status,'returncode':rc,'seconds':round(time.monotonic()-begin,3),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest() if log.exists() else None})
        checkpoint()
        print(name, status, flush=True)
        return status
    checkpoint()
    for name in SCRIPTS:
        run(name,[sys.executable,'-E','-B',str(ROOT/'scripts'/name)],args.timeout)
    if not args.python_only:
        if shutil.which('agda'):
            command = ['agda','-i','.']
            for path in args.agda_include:
                command += ['-i',path]
            report['kernel'] = run('agda', command+[ROOT_MODULE],args.agda_timeout)
        else:
            report['kernel'] = 'UNAVAILABLE'
    report['final_head'] = git('rev-parse','HEAD')
    report['final_status'] = git('status','--porcelain','--untracked-files=no')
    report['python_pass'] = all(c['status']=='PASS' for c in report['checks'] if c['name']!='agda')
    report['full_acceptance'] = bool(report['python_pass'] and report['kernel']=='PASS' and not report['initial_status'] and not report['final_status'] and report['head']==report['final_head'])
    checkpoint()
    return 0 if (report['python_pass'] if args.python_only else report['full_acceptance']) else 1

if __name__ == '__main__':
    raise SystemExit(main())
