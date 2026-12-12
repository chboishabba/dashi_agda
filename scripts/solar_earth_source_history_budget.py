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

# Common indexed history chart. Do not average a source history before
# applying time-varying receiving-state work forms.
from solar_earth_observation_certificate import certificate, witness
from solar_earth_common_source_comparison import psd, clean

def indexed_chart(contract,windows):
    """A stacked source amplitude chart with one block per clock bin.
    Covariance blocks have units W in the declared normalized modes.
    All cross-bin moments are retained if observed. Time weights enter
    work forms exactly once. This is not a phasor approximation theorem.
    """
    keys=('source','boundary','clock','resources','unit','frame','basis','calibration')
    if set(contract)!=set(keys) or any(not isinstance(contract[k],str) or not contract[k] for k in keys):
        raise ValueError('complete history identity required')
    if contract['unit'] not in ('J','normalized work'):
        raise ValueError('work unit')
    if not windows or len({w['id'] for w in windows})!=len(windows):
        raise ValueError('unique time bins required')
    durations=[];dimensions=[];spans=[];end=None
    for w in windows:
        a,b=q(w['start_s']),q(w['end_s'])
        n=w['modes']
        if not isinstance(w['id'],str) or not w['id'] or type(n)!=int or n<1 or b<=a or (end is not None and a!=end):
            raise ValueError('incomplete or overlapping clock')
        durations.append(b-a);dimensions.append(n);spans.append((a,b));end=b
    return dict(contract=dict(contract),windows=tuple(w['id'] for w in windows),
                durations=tuple(durations),dimensions=tuple(dimensions),spans=tuple(spans),
                duration=sum(durations),dimension=sum(dimensions),
                physical_admission=False)

def indexed_form(chart,forms,nonnegative=False,incident_limited=False):
    """One exact form per indexed window, in declared time-local basis.
    Matrices may also be a signed contrast. Incident limit applies only
    to a passive gross terminal form independently admitted in that
    model, not to a controller-powered gross load.
    """
    if set(forms)!=set(chart['windows']):raise ValueError('missing history form')
    blocks=[]
    for k,n,dt in zip(chart['windows'],chart['dimensions'],chart['durations']):
        D=S.Matrix(forms[k])
        if D.shape!=(n,n) or D!=D.H or D.has(S.Float) or any(
                not (S.re(v).is_Rational is True and S.im(v).is_Rational is True) for v in D):
            raise ValueError('exact Hermitian work form required')
        if nonnegative and not psd(D):raise ValueError('negative gross work form')
        if incident_limited and (not psd(D) or not psd(S.eye(n)-D)):
            raise ValueError('passive incident envelope')
        blocks.append(dt*D)
    return S.diag(*blocks)

def indexed_covariance(chart,amplitudes):
    """Exact deterministic stacked history witness; not an assertion
    that an ensemble of arbitrary PSD moments is physically attainable."""
    if set(amplitudes)!=set(chart['windows']):raise ValueError('missing source bins')
    a=[]
    for k,n in zip(chart['windows'],chart['dimensions']):
        v=list(map(complex_q,amplitudes[k]))
        if len(v)!=n:raise ValueError('source block shape')
        a.extend(v)
    a=S.Matrix(a)
    return a*a.H

def objective_bracket(Dlo,Dhi,observations,duals,*,gross=False):
    """Check both Loewner envelopes and signed observation duals.
    Enclosure validity for the actual state/history remains an
    independent premise. Missing dual means unknown, not zero (except
    the trivial lower bound for a nonnegative gross objective).
    """
    Dlo,Dhi=map(S.Matrix,(Dlo,Dhi))
    if Dlo.shape!=Dhi.shape or Dlo!=Dlo.H or Dhi!=Dhi.H or not psd(Dhi-Dlo):
        raise ValueError('unordered work forms')
    if gross and not psd(Dlo):raise ValueError('gross lower not PSD')
    if set(duals)-{'lower','upper'}:raise ValueError('dual sides')
    lo=certificate(Dlo,observations,duals['lower'],'lower')['bound'] if 'lower' in duals else None
    hi=certificate(Dhi,observations,duals['upper'],'upper')['bound'] if 'upper' in duals else None
    if gross:lo=max(S.S.Zero,lo) if lo is not None else S.S.Zero
    if lo is not None and hi is not None and lo>hi:raise ValueError('inconsistent observation bounds')
    return lo,hi

def paired_history_bracket(a,b,observations,duals):
    """Same source/clock/basis and same covariance fibre. Subtract
    Hermitian forms BEFORE applying the observation dual. Costs are
    marginal interval envelopes, unless a separate common cost
    contrast is independently justified. No independence assumption.
    """
    if a['chart']!=b['chart']:raise ValueError('cross-carrier comparison')
    lo,hi=objective_bracket(a['lower']-b['upper'],a['upper']-b['lower'],
                            observations,duals)
    al,au=a['cost'];bl,bu=b['cost']
    lo=None if lo is None or au is None else lo-au+bl
    hi=None if hi is None or bu is None else hi-al+bu
    if lo is not None and hi is not None and lo>hi:raise ValueError('inconsistent contrast')
    return lo,hi

def indexed_history_fixture():
    R=S.Rational
    ct=dict(source='fixture',boundary='fixture',clock='same',resources='same',
            unit='normalized work',frame='same',basis='same',calibration='fixture')
    w=[dict(id='a',start_s=0,end_s=1,modes=1),dict(id='b',start_s=1,end_s=3,modes=1)]
    z=indexed_chart(ct,w);I=S.eye(2)
    A=indexed_form(z,{'a':[[1]],'b':[[0]]},True,True)
    B=indexed_form(z,{'a':[[0]],'b':[[R(1,2)]]},True,True)
    C=indexed_covariance(z,{'a':[[1,0]],'b':[[0,0]]})
    assert A==S.diag(1,0) and B==S.diag(0,1)
    assert witness(A,[(I,1,1)],C)==1 and witness(B,[(I,1,1)],C)==0
    # Same unweighted trace; time-local source changes reverse
    # the outcome. Averaging before applying a changing form is invalid.
    C2=indexed_covariance(z,{'a':[[0,0]],'b':[[1,0]]})
    assert witness(A-B,[(I,1,1)],C)==1 and witness(A-B,[(I,1,1)],C2)==-1
    # Equal-duration variant: the time-averaged covariance is the same,
    # while the time-local objective and its signed contrast reverse.
    zz=indexed_chart(ct,[dict(id='a',start_s=0,end_s=1,modes=1),
                         dict(id='b',start_s=1,end_s=2,modes=1)])
    assert indexed_form(zz,{'a':[[1]],'b':[[1]]})==I
    assert witness(I,[(I,1,1)],C)==witness(I,[(I,1,1)],C2)==1
    assert witness(A-B,[(I,1,1)],C)==1 and witness(A-B,[(I,1,1)],C2)==-1
    # Marginal bounds each [0,1], but paired contrast exactly zero.
    a=dict(chart=z,lower=A,upper=A,cost=(0,0))
    b=dict(chart=z,lower=A,upper=A,cost=(0,0))
    obs=[(I,1,1)]
    assert objective_bracket(A,A,obs,{'upper':[1]},gross=True)==(0,1)
    assert paired_history_bracket(a,b,obs,{'lower':[0],'upper':[0]})==(0,0)
    assert paired_history_bracket(a,b,obs,{})==(None,None)
    try:indexed_form(z,{'a':[[1]]})
    except ValueError:pass
    else:raise AssertionError('missing time bin accepted')
    print('PASS indexed source/material work, paired covariance and missing-clock controls',flush=True)

if __name__=='__main__':indexed_history_fixture()
