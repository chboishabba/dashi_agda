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

RESIDUAL_PIN={
    "solar_finite_aperture_receipt_20261125.json": "8359d496e77c79bf057126a4c5518809039b174b",
    "solar_aperture_current_budget_receipt_20261125.json": "0e209aa0603f46bec1a627b9702af1a23b5b7672",
    "solar_finite_return_refinement_receipt_20261125.json": "c6135d949d21911ca668d59f64f1df705b902cd8",
    "solar_si_covariance_receipt_20261126.json": "44d7508f74010144217aa82077d1cf5df48b7e88",
    "solar_si_material_receipt_20261126.json": "b862d14ea5c6a2ff9ee961f6e794900e9f3d4116",
    "solar_earth_whole_system_steelmen_20261201.json": "a288de24283045ca6449581bc4acb7b7c0832a6e"
}

def residuals():
    """Reconcile prior matched normalized outputs. Ceiling gap is not
    dissipated heat; no physical efficiency, source scaling or design."""
    vals=[]
    for name,sha in RESIDUAL_PIN.items():
        raw=(ROOT/name).read_bytes()
        if hashlib.sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()!=sha:
            raise ValueError('residual receipt identity mismatch')
        vals.append(json.loads(raw,parse_float=F))
    f,a,r,s,m,st=vals
    def partition(x):
        full,restricted,load,useful=(x[k] for k in ('full','restricted_ideal','load','useful'))
        if not full>=restricted>=load>=useful>=0:
            raise ValueError('non-nested receipt values')
        gaps=(full-restricted,restricted-load,load-useful)
        assert sum(gaps)+useful==full
        return dict(full=full,restricted=restricted,load=load,useful=useful,
                    subspace_gap=gaps[0],termination_gap=gaps[1],internal_nonuseful=gaps[2],
                    restricted_over_full=restricted/full if full else None,
                    load_over_restricted=load/restricted if restricted else None,
                    useful_over_load=useful/load if load else None)
    selected=partition(f['selected_1m2_TE_x_5mHz'])
    return dict(selected=selected,other=[partition(x) for x in f['selected_square_TE_x_7_83']],
                combined_feasible=a['combined_budget']['feasible'],
                combined_cases=a['combined_budget']['budget_cases'],
                physical_useful_upper=None,physical_admission=False)

GAP_PIN={
    "solar_finite_aperture_receipt_20261125.json": "8359d496e77c79bf057126a4c5518809039b174b",
    "solar_aperture_current_budget_receipt_20261125.json": "0e209aa0603f46bec1a627b9702af1a23b5b7672",
    "solar_finite_return_refinement_receipt_20261125.json": "c6135d949d21911ca668d59f64f1df705b902cd8",
    "solar_metric_charge_weld_receipt_20261125.json": "6da6e105a421c79b740228f23fd625ee36559abc",
    "solar_s2_distributed_port_receipt_20261125.json": "a30f55346d45126e93423af6dacb6b517dd2f735",
    "xciv_loaded_admittance_receipt_20261125.json": "8dfc5eca58dda36c89f97db50de23213f9019a27",
    "xcii_passive_fixed_source_receipt_20261125.json": "ce91e97529be5cdd25906a66508921cc5bd5c2fe"
}

def receiver_gap_audit():
    """Prior normalized diagnostic comparisons only. Different source
    boundaries cannot be spliced into a physical efficiency chain."""
    vals=[]
    for name,sha in GAP_PIN.items():
        raw=(ROOT/name).read_bytes()
        if hashlib.sha1(('blob %d\0'%len(raw)).encode()+raw).hexdigest()!=sha:
            raise ValueError('gap receipt identity mismatch')
        vals.append(json.loads(raw,parse_float=F))
    f,a,r,m,d,x,p=vals
    u=f['selected_square_TE_x_7_83'][0]
    z=a['selected_square_1m2_7_83_TE_x']
    lo,hi=z['unclamped_l1'],z['unclamped_l1_l2']
    rows=r['selected_square_1m2_7_83_TE_x_g1'];first,last=rows[0],rows[-1]
    return dict(
        modal_ideal_ratio=hi['ideal']/lo['ideal'],
        modal_useful_ratio=hi['useful']/lo['useful'],
        finite_return_load_increment=first['load']-u['load'],
        finite_return_reported_heat=first['return_heat'],
        finite_return_useful_relative_change=(first['useful']-u['useful'])/u['useful'],
        finite_return_last_over_first=last['useful']/first['useful'],
        global_ledger_to_selected_output=f['execution']['max_energy_residual']/f['selected_1m2_TE_x_5mHz']['useful'],
        global_ledger_scope='campaign maximum, not error bound on selected row',
        distributed_port_rank=d['port_rank'],
        distributed_dc_cycle_nullity=d['dc_cycle_nullity'],
        inner_boundary_fractions=[p['exact'][k]['eta'] for k in ('series_rc','magnetic_loss')],
        inner_boundary_scope='different normalized imposed source; no product with exterior cap',
        physical_useful_upper=None,physical_admission=False)

def fixture():
    r=reconcile();s=steelmen();d=residuals()
    from solar_earth_frozen_receiver_accuracy import fixture as frozen_accuracy_fixture
    frozen_accuracy_fixture()
    g=receiver_gap_audit()
    assert F(1,10)<g['modal_ideal_ratio']<F(1,2)
    assert F(4,5)<g['modal_useful_ratio']<1
    assert abs(g['finite_return_useful_relative_change'])<F(1,10**9)
    assert g['global_ledger_to_selected_output']>100
    assert g['physical_useful_upper'] is None
    assert d['selected']['load_over_restricted']<F(1,10**12)
    assert d['combined_feasible']==250 and d['combined_cases']==576
    assert s['reported_ratio']>10**4 and s['comparison']=='NOT_LIKE_FOR_LIKE'
    assert s['physical_useful_bound']['useful_upper_J'] is None
    assert r['rows']==3087 and r['records']==208
    assert r['proxy_min_common_error_TJ']==F(51,20)
    assert r['cost_to_gross']>10**10
    print('PASS digest-bound receipt joins and conditional reported-cost comparison',flush=True)

if __name__=='__main__':
    print(json.dumps(dict(evidence=reconcile(),steelmen=steelmen(),residuals=residuals(),receiver_gap=receiver_gap_audit()),default=str,indent=2))
