"""Exact source-history covariance and restored net-work bracket.

Input is a declared synchronous calibrated or synthetic packet. This
validates arithmetic and identity, NOT calibration or source attribution.
No mixing of incompatible source regions, frames, modes or event windows.
"""
from pathlib import Path
import json,hashlib
import sympy as S

def q(x):
    if isinstance(x,float):raise ValueError('exact decimal string or integer required')
    v=S.Rational(x)
    return v

def complex_q(x):
    if len(x)!=2:raise ValueError('real/imag pair')
    return q(x[0])+S.I*q(x[1])

def covariance(samples,n):
    """RMS complex modal coefficients in sqrt(W); explicit durations s.
    Orthogonal modes normalized to unit incident power by the caller.
    No conversion of uncalibrated E/B observations into source watts.
    """
    if not samples or n<1:raise ValueError('empty carrier')
    C=S.zeros(n);duration=S.S.Zero;end=None
    for row in samples:
        lo,hi=q(row['start_s']),q(row['end_s'])
        if hi<=lo or (end is not None and lo!=end):raise ValueError('gap or overlap')
        a=S.Matrix(list(map(complex_q,row['amplitudes'])))
        if a.shape!=(n,1):raise ValueError('modal shape')
        C+=(hi-lo)*a*a.H;duration+=hi-lo;end=hi
    return C/duration,duration

def history_bracket(rows,storage_restored=False):
    """One collector, same boundary, disjoint contiguous windows.
    Every per-window lower/upper is conditional on supplied certificates.
    Costs include source/controller gross work, transitions, parasitics;
    recovery credits must already be independently bounded and included
    in useful output. No implicit storage release credit.
    """
    if not rows or storage_restored is not True:raise ValueError('restoration missing')
    low=high=T=S.S.Zero;end=None
    key=(rows[0]['boundary_id'],rows[0]['collector_id'],rows[0]['source_history_id'])
    if not all(isinstance(x,str) and x for x in key):raise ValueError('identity')
    for row in rows:
        if tuple(row[x] for x in ('boundary_id','collector_id','source_history_id'))!=key:
            raise ValueError('cross-carrier addition')
        lo,hi=q(row['start_s']),q(row['end_s'])
        if hi<=lo or (end is not None and lo!=end):raise ValueError('gap or overlap')
        L,U,Clo,Chi=map(q,(row['useful_lower_W'],row['useful_upper_W'],row['cost_lower_W'],row['cost_upper_W']))
        if not 0<=L<=U or not 0<=Clo<=Chi:raise ValueError('bound domain')
        dt=hi-lo;low+=dt*(L-Chi);high+=dt*(U-Clo);T+=dt;end=hi
    return dict(duration_s=T,net_lower_J=low,net_upper_J=high,mean_lower_W=low/T,mean_upper_W=high/T,
                classification='POSITIVE_CONDITIONAL_LOWER' if low>0 else 'NONPOSITIVE_CONDITIONAL_UPPER' if high<=0 else 'UNRESOLVED',
                physical_admission=False)

def packet(path,expected_sha256):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=expected_sha256:raise ValueError('source packet digest')
    z=json.loads(raw)
    for k in ('source_history_id','boundary_id','frame','modal_basis_id','calibration_id','source_attribution'):
        if not isinstance(z.get(k),str) or not z[k]:raise ValueError('missing source metadata '+k)
    if z.get('units')!='sqrt(W)' or z.get('normalization')!='RMS unit incident power modes':
        raise ValueError('explicit power carrier required')
    C,T=covariance(z['samples'],z['mode_count'])
    return dict(covariance=C,duration_s=T,incident_mean_W=S.trace(C),source_sha256=expected_sha256,
                physical_admission=False)

def fixture():
    rows=[dict(start_s=0,end_s=1,amplitudes=[[1,0],[0,0]]),
          dict(start_s=1,end_s=3,amplitudes=[[0,0],[0,1]])]
    C,T=covariance(rows,2);assert C==S.diag(S.Rational(1,3),S.Rational(2,3)) and T==3
    a=dict(boundary_id='fixture',collector_id='same',source_history_id='same',
           start_s=0,end_s=1,useful_lower_W='2',useful_upper_W='3',cost_lower_W='1',cost_upper_W='1')
    b=dict(a,start_s=1,end_s=2,useful_lower_W='0',useful_upper_W='1')
    assert history_bracket([a,b],True)['net_lower_J']==0
    try:history_bracket([a,dict(b,collector_id='other')],True)
    except ValueError:pass
    else:raise AssertionError('cross-carrier history')
    print('PASS exact covariance and net history arithmetic controls',flush=True)
if __name__=='__main__':fixture()
