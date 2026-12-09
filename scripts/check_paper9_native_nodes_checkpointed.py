#!/usr/bin/env python3
"""Exact arithmetic diagnostic for the actual native nodes 0..42, not Agda acceptance."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
from time import monotonic
import check_paper9_full_hecke_symmetry as original
import check_paper9_signed_integer_matrix_weld as signed

ROOT = Path(__file__).resolve().parent
NODES = set(range(43))
COUNT = 1723 + 43 + 43


def main():
    if not __debug__:
        raise RuntimeError('assertions required')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--checkpoint', type=Path, required=True)
    ap.add_argument('--nodes-per-run', type=int, default=43)
    ap.add_argument('--budget-seconds', type=float, default=75)
    args = ap.parse_args()
    if not 1 <= args.nodes_per_run <= 43 or not 0 < args.budget_seconds <= 80:
        ap.error('use 1..43 nodes and <=80 seconds soft budget, external timeout 90s')
    start = monotonic()
    names = (Path(__file__).name, 'check_paper9_full_hecke_symmetry.py',
             'check_paper9_signed_integer_matrix_weld.py', 'paper9_hecke_packed_mul.cpp')
    fp = {}
    for name in names:
        raw = (ROOT/name).read_bytes()
        fp[name] = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    path = args.checkpoint
    state = json.loads(path.read_text()) if path.exists() else {'schema':1,'blobs':fp,'nodes':{}}
    if state.get('schema') != 1 or state.get('blobs') != fp:
        raise ValueError('checkpoint source mismatch')
    for k,v in state['nodes'].items():
        if str(int(k))!=k or int(k) not in NODES or v!=COUNT:
            raise ValueError('malformed node receipt')
    pending = sorted(NODES-{int(k) for k in state['nodes']})
    if pending:
        with tempfile.TemporaryDirectory() as tmp:
            lib = Path(tmp)/'mul.so'
            subprocess.run(['g++','-O3','-shared','-fPIC',str(ROOT/'paper9_hecke_packed_mul.cpp'),'-lgmp','-o',str(lib)],check=True)
            dll = ctypes.CDLL(str(lib)); original._mul = dll.multiply
            original._mul.argtypes = [ctypes.c_char_p,ctypes.c_size_t,ctypes.c_char_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t]
            original._mul.restype = None
            phi,diag,fixed,divisions = original.matrix()
            j = original.junit(signed.M)
            powers = [[1]+[0]*signed.D]
            for _ in range(signed.D):
                powers.append(original.conv(powers[-1],j[:signed.D+1],signed.D))
            for node in pending[:args.nodes_per_run]:
                if monotonic()-start >= args.budget_seconds: break
                assert signed.check_node(node,j,phi,powers)==COUNT
                state['nodes'][str(node)]=COUNT
                path.parent.mkdir(parents=True,exist_ok=True)
                with tempfile.NamedTemporaryFile(mode='w',dir=path.parent,delete=False) as f:
                    temp=Path(f.name); json.dump(state,f,sort_keys=True,indent=2); f.write('\n'); f.flush(); os.fsync(f.fileno())
                os.replace(temp,path)
                print('PASS native node',node,COUNT,flush=True)
    done=len(state['nodes'])
    print('COMPLETE' if done==43 else 'CHECKPOINT',done,'/ 43 nodes;',done*COUNT,'/',43*COUNT,'equations',flush=True)
    return 0 if done==43 else 3

if __name__=='__main__': raise SystemExit(main())
