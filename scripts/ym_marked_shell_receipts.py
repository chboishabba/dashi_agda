#!/usr/bin/env python3
"""Bounded-run marked outer-shell assembly; finite Float64, not directed.
Each record is produced after its original component's residual gate.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import tempfile
from itertools import product
from fractions import Fraction
from ym_marked_momentum import canonical_node, momentum

from check_ym_outer_direct_node import split_su2_node

IDX=tuple(product(range(3),range(2)))
PARTS={'tadpole0':('tadpole0',),'tadpole2':('tadpole2','haar'),
       'same':('same',),'forward':('forward',),'reverse':('reverse',)}
OWNERS=('check_ym_marked_joint_taylor.py','check_ym_mixed_wave_generated.py',
        'check_ym_two_depth_generated.py','check_ym_outer_direct_node.py',
        'check_ym_orientation_low_rank.py','ym_outer_rank45.py','ym_marked_momentum.py','ym_marked_shell_receipts.py')


def producer_hashes(root):
    return {name:hashlib.sha256((Path(root)/name).read_bytes()).hexdigest() for name in OWNERS}


def identity(node,weights,hashes,denominator=1):
    node,denominator=canonical_node(node,denominator)
    node=list(node); weights=list(map(float,weights))
    if len(weights)!=6 or not all(map(math.isfinite,weights)):raise ValueError('six finite orientation weights required')
    if set(hashes)!=set(OWNERS) or any(not isinstance(h,str) or len(h)!=64 or any(c not in '0123456789abcdef' for c in h) for h in hashes.values()):raise ValueError('incomplete owner fingerprints')
    return {'schema':2,'depth':2,'mu':0,'nu':1,'node':node,'denominator':denominator,'weights':weights,
            'scheme':'SU2-original-ordered-adjacent-float64','owners':dict(hashes)}


def record(key,part,out):
    if part not in PARTS or set(out)!=set(PARTS[part]):raise ValueError('unexpected shell component inventory')
    # All six Taylor entries, including structural zeros, explicitly recorded.
    result={}
    for term,jet in out.items():
        if not set(jet)<=set(IDX):raise ValueError('unexpected Taylor index')
        values=[float(jet.get(a,0.)) for a in IDX]
        if not all(map(math.isfinite,values)):raise ValueError('nonfinite Taylor coefficient')
        result[term]=values
    return {'identity':key,'part':part,'terms':result}


def write(path,receipt):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w',dir=path.parent,delete=False) as f:
        temp=f.name
        try:
            json.dump(receipt,f,sort_keys=True,allow_nan=False);f.write('\n');f.flush();os.fsync(f.fileno())
        except BaseException:
            os.unlink(temp);raise
    try:os.replace(temp,path)
    except BaseException:
        os.unlink(temp);raise


def assemble(records,expected_hashes=None):
    records=list(records)
    if len(records)!=len(PARTS):raise ValueError('exactly five component receipts required')
    key=records[0]['identity'];valid=identity(key['node'],key['weights'],key['owners'],key['denominator'])
    if key!=valid:raise ValueError('unsupported source identity')
    if expected_hashes is not None and key['owners']!=expected_hashes:raise ValueError('receipt owners differ from current source pin')
    seen=set();terms={}
    for r in records:
        if r['identity']!=key:raise ValueError('mixed source identities')
        part=r['part']
        if part not in PARTS or part in seen or set(r['terms'])!=set(PARTS[part]):raise ValueError('duplicate or invalid component')
        seen.add(part)
        for name,values in r['terms'].items():
            if len(values)!=len(IDX) or any(type(x) not in (float,int) or not math.isfinite(x) for x in values):raise ValueError('invalid Taylor coefficients')
            terms[name]=values
    if seen!=set(PARTS):raise ValueError('incomplete component coverage')
    total={a:math.fsum(v[i] for v in terms.values()) for i,a in enumerate(IDX)}
    if not any(key['node']) and abs(total[0,0]+3.3770833333333385)>1e-7:raise ArithmeticError('original central holonomy control failed')
    if len(set(key['weights']))==1 and max(abs(total[a]) for a in IDX if a[1])>1e-7:raise ArithmeticError('uniform source cancellation failed')
    k=momentum(key['node'],key['denominator'])
    direct,pure=split_su2_node(total,4,k,0,1,key['weights'])
    return {'identity':key,'terms':terms,'total':[total[a] for a in IDX],
            'direct_p2':[direct[2,0],direct[2,1]],'pure_adjoint_p2_per_CA':[pure[2,0],pure[2,1]],
            'taylor_indices':[list(a) for a in IDX]}


def assemble_grid(records,M,expected_hashes=None):
    """Complete periodic diagnostic, exact accumulation of binary64 centers.

    Each node still needs all five components. No interval/winding assertion.
    """
    if type(M) is not int or not 1<=M<=2**24:
        raise ValueError('positive integer grid side <= 2**24 required')
    groups={};common=None
    for rec in records:
        key=rec['identity']
        n,d=canonical_node(key['node'],key['denominator'])
        if list(n)!=key['node'] or d!=key['denominator']:
            raise ValueError('noncanonical node identity')
        if any((M*x)%(2*d) for x in n):
            raise ValueError('node outside selected periodic grid')
        rest={k:v for k,v in key.items() if k not in ('node','denominator')}
        if common is None:common=rest
        elif rest!=common:raise ValueError('mixed grid source identities')
        groups.setdefault((n,d),[]).append(rec)
    if len(groups)!=M**4:
        raise ValueError('incomplete periodic node coverage')
    sums={field:None for field in ('total','direct_p2','pure_adjoint_p2_per_CA')}
    for rs in groups.values():
        out=assemble(rs,expected_hashes)
        for field in sums:
            v=[Fraction.from_float(float(x)) for x in out[field]]
            sums[field]=v if sums[field] is None else [x+y for x,y in zip(sums[field],v)]
    return {'grid_side':M,'node_count':M**4,'identity':common,
            'status':'complete-float64-grid-centers-not-directed',
            'exact_binary64_center_means':{k:[str(x/M**4) for x in v] for k,v in sums.items()}}


def main():
    p=argparse.ArgumentParser();p.add_argument('receipts',nargs='+',type=Path);p.add_argument('--grid-side',type=int);p.add_argument('--output',type=Path);a=p.parse_args()
    rs=(json.loads(f.read_text()) for f in a.receipts);pins=producer_hashes(Path(__file__).resolve().parent)
    out=assemble(rs,pins) if a.grid_side is None else assemble_grid(rs,a.grid_side,pins)
    if a.output:write(a.output,out)
    print(json.dumps(out,sort_keys=True,allow_nan=False))

if __name__=='__main__':main()
