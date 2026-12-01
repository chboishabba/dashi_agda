"""Read-only receipt reconciliation. Exact decimal arithmetic on reported
numbers is not an outward enclosure of the original numerical solver.
No physical operating parameters or intervention inferred.
"""
import hashlib,json
from pathlib import Path
from fractions import Fraction as F

ROOT=Path(__file__).resolve().parents[1]/'Artifacts'/'smith-filsinger'
PIN={
    "solar_population_energy_radar_replay_receipt_20261126.json": "7008e9ffde457f3148e351d12564ecec0fa7301c",
    "solar_model_input_geometry_receipt_20261126.json": "00f122a945f98199a16bd0f8516995765b0a53ef",
    "solar_physical_model_replay_20261126.json": "910aad4c61f10db2d56fd6462822576aef363d61",
    "solar_retarded_current_replay_20261126.json": "a7c387e4526e6b6f38ca5ae14fe667a4489a3034",
    "solar_material_exterior_weld_receipt_20261128.json": "31a1b4fcc3fd80a40ba9c8be168763896395ca66",
    "solar_original_data_receipt_20261126.json": "59da4f2401858e3a08057a47d8a33fd6b4bdee14",
    "solar_fieldline_correspondence_receipt_20261126.json": "6e8e1905fcf4a6b761929be2be526bd029794fc3",
    "solar_lower_boundary_receipt_20261126.json": "0ad3aebca08e36ff2155835b59cebe7594c7acac",
    "solar_ground_bridge_receipt_20261126.json": "9dd2a7c4375ed689fffa8a857b1df6b8f52d6c02"
}
def read(name):
    raw=(ROOT/name).read_bytes()
    if hashlib.sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()!=PIN[name]:
        raise ValueError('receipt identity mismatch')
    return json.loads(raw,parse_float=F)

def reconcile():
    r,g,m,t,w,s,l,b,d=[read(n) for n in PIN]
    assert r['radar']['products']['6400']['sha256']==g['source_sha256']
    assert m['tensor']['packet_sha256']==t['replay']['packet_sha256']
    assert r['radar']['region_rows']==g['rows']==m['rows']==t['replay']['rows']
    assert r['radar']['records']==g['records']==m['records']==t['replay']['records']
    assert s['hashes']['PF_fig_PF.nc']==l['hashes']['PF_fig_PF.nc']
    assert s['hashes']['PF_fig_JH.nc']==b['hashes']['PF_fig_JH.nc']
    assert s['hashes']['auslamp-qld-phase-3-edi.zip']==d['archive_sha256']
    x=w['rows'][0]
    gross=x['modulated_allocation_relaxation_upper_W']-x['baseline_diagonal_load_W']
    cost=x['conditional_same_mean_heater_W']
    assert gross>0 and cost>gross
    # Two alternative proxies, no probability or actual basal flow inferred.
    J,H=F('12.4'),F('7.3')
    return dict(rows=m['rows'],records=m['records'],
        packet=m['tensor']['packet_sha256'],
        model_frequency_Hz=m['tensor']['frequencies_Hz'],
        gross_reported_W=gross,conditional_cost_W=cost,
        conditional_margin_W=gross-cost,cost_to_gross=cost/gross,
        proxy_min_common_error_TJ=(J-H)/2,
        physical_net=None,physical_admission=False)

STEELMAN_PIN={
    "solar_ground_p1_receipt_20261125.json": "d37b38d7bbb5baf1d328e9d5f78bd1b4a13df6e0",
    "solar_si_covariance_receipt_20261126.json": "44d7508f74010144217aa82077d1cf5df48b7e88",
    "solar_finite_return_refinement_receipt_20261125.json": "c6135d949d21911ca668d59f64f1df705b902cd8",
    "solar_earth_physical_boundary_decision_20261201.json": "f62e3918d2ac0fe22ad4a94c6f17119ac0759a11",
    "solar_earth_joint_feasibility_gate_20261201.json": "b89b168fb5592f958be9cb811c3d0b480421f415",
    "solar_material_exterior_weld_receipt_20261128.json": "31a1b4fcc3fd80a40ba9c8be168763896395ca66"
}

def steelmen():
    """Read-only comparison of prior receipt values. Ratios do not
    decompose a physical difference. Both source and load contracts
    must agree before an efficiency comparison is meaningful."""
    vals=[]
    for name,sha in STEELMAN_PIN.items():
        raw=(ROOT/name).read_bytes()
        if hashlib.sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()!=sha:
            raise ValueError('steelman receipt identity mismatch')
        vals.append(json.loads(raw,parse_float=F))
    p,s,f,b,g,w=vals
    a=p['selected'];z=s['best_grid'];u=s['best_1m2']
    assert s['source']['incident_global_modal_W']==1
    return dict(reported_ratio=a[-1]['load_fraction']/z['full_W'],
        planar_within_chart_spread=a[-1]['load_fraction']/a[0]['load_fraction'],
        spherical_reported_case_ratio=z['full_W']/u['full_W'],
        reference_admittance_S=s['SI']['reference_admittance_S'],
        common_frequencies_Hz=sorted(set(p['fixtures']['f_Hz'])&set(s['grid']['frequencies_Hz'])),
        refinement=f['refinement_relative_useful_changes'],
        comparison='NOT_LIKE_FOR_LIKE',
        unmatched=('source support and covariance','material operator',
                   'selected frequency','load class','current and resource constraints'),
        physical_useful_bound=b['bound'],physical_admission=False)

def fixture():
    r=reconcile();s=steelmen()
    assert s['reported_ratio']>10**4 and s['comparison']=='NOT_LIKE_FOR_LIKE'
    assert s['physical_useful_bound']['useful_upper_J'] is None
    assert r['rows']==3087 and r['records']==208
    assert r['proxy_min_common_error_TJ']==F(51,20)
    assert r['cost_to_gross']>10**10
    print('PASS digest-bound receipt joins and conditional reported-cost comparison',flush=True)

if __name__=='__main__':
    print(json.dumps(dict(evidence=reconcile(),steelmen=steelmen()),default=str,indent=2))
