"""Quantitative receiver-first feasibility atlas. Reuse committed receipts
without cross-normalizing incompatible natural-source and load carriers.
No operational transmitter parameters or measured net gain inferred.
"""
from pathlib import Path
import json,hashlib,argparse
from fractions import Fraction as Q
import sympy as S

ROOT=Path(__file__).resolve().parents[1]/'Artifacts'/'smith-filsinger'
PIN={
    'solar_original_data_receipt_20261126.json':'59da4f2401858e3a08057a47d8a33fd6b4bdee14',
    'solar_ground_p1_receipt_20261125.json':'d37b38d7bbb5baf1d328e9d5f78bd1b4a13df6e0',
    'solar_si_covariance_receipt_20261126.json':'44d7508f74010144217aa82077d1cf5df48b7e88',
    'solar_incident_port_replay_20261126.json':'beda2c089fdce7e93b93664e3fb07e2529604e33',
}
def load(name):
    data=(ROOT/name).read_bytes()
    digest=hashlib.sha1(('blob %d\0'%len(data)).encode()+data).hexdigest()
    if digest!=PIN[name]:raise ValueError('source blob mismatch: '+name)
    return json.loads(data,parse_float=Q)
def summarize():
    a,b,s,d=[load(n) for n in PIN]
    da=a['ped_alfven_GW'][0]-a['ped_alfven_GW'][1]
    dc=a['ped_dc_GW'][0]-a['ped_dc_GW'][1]
    return dict(alfven_delta_GW=da,relative_delta=da/a['ped_alfven_GW'][1],
        dc_delta_GW=dc,total_diagnostic_delta_GW=da+dc,
        peak_equivalent_area_m2=a['baseline_map_GW']*10**12/a['peak_alfven_mW_m2'],
        planar=[dict(wavelength_km=r['lambda_km'],load_W_per_1kW=1000*r['load_fraction'],
          outer_W_per_1kW=1000*r['conjugate_match_fraction'],
          restricted_headroom_W_per_1kW=1000*r['incremental_control_budget_fraction']) for r in b['selected']],
        planar_max_W_per_1kW=1000*b['maximum']['load_fraction'],
        spherical_best=s['best_grid'],
        synthetic_recovery_advantage=d['cases']['on']['optimized_ideal_net']-d['cases']['on']['baseline_ideal_net'],
        physical_net=None,physical_admission=False)

def scalar_loaded(d,a,b,g,L):
    """Exact real scalar fixed exterior forcing; a effective source
    admittance including upstream feedback, b other loss, g sheet,
    L ideal direct load at selected field port. No claim that a real
    ground collector implements L or that d,a remain fixed with physical
    atmospheric control outside this model.
    """
    d,a,b,g,L=map(S.Rational,(d,a,b,g,L))
    if a<=0 or min(b,g,L)<0:raise ValueError('passive scalar chart')
    H=a+b+g;E=d/(H+L);P=L*E**2;cap=d*d/(4*H)
    assert S.simplify(cap-P-d*d*(H-L)**2/(4*H*(H+L)**2))==0
    return dict(field=E,useful=P,ideal_cap=cap,ideal_load=H,
                source_work=d*E,internal_loss=H*E**2)

def scalar_reverse(d,a,b,passive_g,paid,margin):
    """Necessary/sufficient in selected static ideal direct-load chart.
    Baseline is strongest passive L at FIXED baseline material. Active
    cap minus controller and passive cap. No natural baseline material
    alternatives claimed exhausted, no excitation law inferred."""
    d,a,b,g,C,M=map(S.Rational,(d,a,b,passive_g,paid,margin))
    if a<=0 or min(b,g,C,M)<0 or d==0:raise ValueError('reverse chart')
    P=d*d/(4*(a+b+g));need=P+C+M
    hi=d*d/(4*need)-a-b
    return dict(passive_max=P,required_active_useful=need,
                nonnegative_sheet_feasible=hi>=0,sheet_upper=hi,
                strict_advantage_requires_strict_inequality=True)

def compare_intervals(active,passive,cost,restored):
    """Same source, geometry and resource contract supplied by caller.
    Bounds for strongest passive comparator, not a chosen weak load.
    No positive classification unless restoration is independently given."""
    if restored is not True:raise ValueError('full return missing')
    a,A=map(Q,active);p,P=map(Q,passive);c,C=map(Q,cost)
    if not (0<=a<=A and 0<=p<=P and 0<=c<=C):raise ValueError('invalid interval')
    lo,hi=a-P-C,A-p-c
    return dict(lower=lo,upper=hi,classification='POSITIVE_CONDITIONAL' if lo>0 else 'NONPOSITIVE_CONDITIONAL' if hi<=0 else 'UNRESOLVED')

def material_fibre_ratio(initial,target):
    """Fixed B, collisions and species proportions, same vertical shape.
    Linear cold sheet law. NOT an actuator or a unique density profile."""
    s,t=map(Q,(initial,target))
    if s<=0 or t<0:raise ValueError('conductance chart')
    return t/s

def same_incident_planar():
    from solar_earth_coarse_source_access import plane_case
    rows=[]
    for wavelength in (100,1000,10000):
        p=plane_case(.005,wavelength,5,5,.01)
        a=plane_case(.005,wavelength,3,5,.01)
        lo=1000*(a['resistive_candidate']-p['fixed_source_outer'])
        hi=1000*(a['fixed_source_outer']-p['resistive_candidate'])
        rows.append(dict(wavelength_km=wavelength,passive=p,active=a,gross_interval_W_per_kW=[lo,hi]))
    return rows

def fixture():
    z=summarize();assert z['alfven_delta_GW']>0 and z['dc_delta_GW']<0
    assert material_fibre_ratio(5,3)==Q(3,5)
    p=scalar_loaded(2,1,1,5,7);a=scalar_loaded(2,1,1,3,5)
    assert p['useful']==S.Rational(1,7) and a['useful']==S.Rational(1,5)
    assert a['useful']-p['useful']==S.Rational(2,35)
    assert scalar_reverse(2,1,1,5,S.Rational(2,35),0)['sheet_upper']==3
    assert compare_intervals(['1/5','1/5'],['1/7','1/7'],['2/35','2/35'],True)['upper']==0
    assert compare_intervals([0,1],[0,1],[0,1],True)['classification']=='UNRESOLVED'
    for r in same_incident_planar():assert r['gross_interval_W_per_kW'][0]<=r['gross_interval_W_per_kW'][1]
    print('PASS pinned receipt arithmetic, ideal scalar load optimum, reverse threshold and net interval',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--fixture',action='store_true');a=p.parse_args()
    if a.fixture:fixture()
    else:print(json.dumps(summarize(),default=str,indent=2))
