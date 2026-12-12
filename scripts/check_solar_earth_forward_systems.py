"""Forward-system checks only; no inverse sweep or CI.

Run one family at a time, 90s maximum, durable source-bound checkpoint.
Local user executes after all forward-system sources are ready.
"""
import argparse,hashlib,json,signal,time
from pathlib import Path
import solar_earth_whole_system_atlas as atlas
import solar_earth_moving_planetary_system as moving
import solar_earth_active_population_system as active
import solar_earth_native_closed_shell as shell
import solar_earth_planetary_receiver as receiver
import solar_earth_upstream_receiver_weld as upstream
import solar_earth_atmospheric_state_fibre as material
import solar_earth_alfven_flux_tube_geometry as tube
import solar_earth_joint_receiver_fibre as joint
import solar_earth_atmospheric_history_fibre as history
import solar_earth_native_material_receiver as native_material
import solar_earth_causal_planetary_mesh as causal
import solar_earth_causal_material_transport as transport
import solar_earth_planetary_history_inverse as inverse
import solar_earth_planetary_history_bounds as bounds
import solar_earth_planetary_history_jvp as jvp
import solar_earth_mhd_boundary_work as mhd
import solar_earth_planetary_empty_support_jet as right
import solar_earth_planetary_field_residual as residual
import solar_earth_mhd_characteristic_weld as characteristic
import solar_earth_mhd_conservative_cells as mhd_cells
import solar_earth_common_source_comparison as common
import solar_earth_observation_certificate as obs
import solar_earth_three_two_phase_geometry as phase32
import solar_earth_three_two_interaction_exact as interaction32
import solar_earth_resonance_hyperfabric as resonance
import solar_earth_resonance_reaction_projection as reaction_projection
import solar_earth_resonance_moment_fibre as resonance_moments
import solar_earth_resonance_history_audit as resonance_history
import solar_earth_material_work_commutator as material_work
import solar_earth_joint_feasibility_gate as feasibility_gate
import solar_earth_evidence_join as evidence_join
import solar_earth_event_observation_join as event_join

def main():
    p=argparse.ArgumentParser();p.add_argument('--work',required=True);p.add_argument('--seconds',type=int,default=85)
    a=p.parse_args()
    if not 0<a.seconds<=90:p.error('bounded seconds')
    def stop(*_):raise SystemExit(75)
    signal.signal(signal.SIGALRM,stop);signal.alarm(a.seconds)
    root=Path(a.work);root.mkdir(parents=True,exist_ok=True)
    names=['solar_earth_whole_system_atlas.py','solar_earth_moving_planetary_system.py',
           'solar_earth_active_population_system.py','solar_earth_native_closed_shell.py',
           'solar_earth_planetary_motion_work.py','solar_coarse_joint_budget.py',
           'solar_earth_coarse_finite_access.py','check_smith_filsinger_solar_si_covariance.py',
           'solar_earth_population_transport.py','solar_earth_incident_port.py',
           'solar_earth_spatial_transport.py','solar_earth_coupled_cell.py','solar_earth_retarded_current.py',
           'solar_earth_planetary_receiver.py','solar_earth_upstream_receiver_weld.py','solar_earth_atmospheric_state_fibre.py','solar_earth_alfven_flux_tube_geometry.py','solar_earth_joint_receiver_fibre.py','solar_earth_atmospheric_history_fibre.py','solar_endpoint_inverse_fibre.py','solar_earth_native_material_receiver.py','solar_original_thermal_replay.py','solar_population_event.py','solar_earth_causal_planetary_mesh.py','solar_earth_causal_material_transport.py','solar_earth_planetary_history_inverse.py','solar_earth_planetary_history_bounds.py','solar_earth_planetary_history_jvp.py','solar_earth_mhd_boundary_work.py','solar_earth_planetary_empty_support_jet.py','solar_earth_planetary_field_residual.py','solar_earth_mhd_characteristic_weld.py','solar_earth_mhd_conservative_cells.py','solar_earth_common_source_comparison.py','solar_earth_observation_certificate.py','solar_earth_three_two_phase_geometry.py','solar_earth_three_two_interaction_exact.py','solar_earth_resonance_hyperfabric.py','solar_earth_resonance_reaction_projection.py','solar_earth_resonance_moment_fibre.py','solar_earth_resonance_history_audit.py','solar_earth_material_work_commutator.py','solar_earth_joint_feasibility_gate.py','solar_earth_evidence_join.py','solar_earth_event_observation_join.py','solar_population_amplitude_event.py','solar_material_interval.py','solar_event_rounding.py','solar_material_generator_jvp.py','solar_thermal_population_tangent.py','solar_spherical_material_weld.py','solar_spherical_geometry.py','solar_spherical_whitney.py','solar_metric_cochain_weld.py','solar_physical_cone.py','solar_matrix_storage.py','check_solar_earth_forward_systems.py']
    identity={n:hashlib.sha256(Path(__file__).with_name(n).read_bytes()).hexdigest() for n in names}
    def save(path,z):
        tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(z,indent=2));tmp.replace(path)
    ip=root/'identity.json'
    if ip.exists():
        if json.loads(ip.read_text())!=identity:raise ValueError('changed source identity')
    else:save(ip,identity)
    start=time.monotonic();new=0
    for j,(name,fn) in enumerate([('event-observation-join',event_join.fixture),('evidence-join',evidence_join.fixture),('joint-feasibility',feasibility_gate.fixture),('material-work-commutator',material_work.fixture),('native-paired-work',material_work.native_fixture),('resonance-history',resonance_history.fixture),('native-work-faces',resonance_history.native_fixture),('resonance-moments',resonance_moments.fixture),('reaction-resonance',reaction_projection.fixture),('reaction-donor-replay',reaction_projection.donor_fixture),('resonance-cube',resonance.fixture),('native-resonance-parity',resonance.native_fixture),('interaction-3-2',interaction32.fixture),('phase-3-2',phase32.fixture),('observation-certificate',obs.fixture),('common-source',common.fixture),('queue-residual',residual.queue_fixture),('mhd-cells',mhd_cells.fixture),('empty-support',right.fixture),('field-residual',residual.fixture),('characteristic',characteristic.fixture),('history-bounds',bounds.fixture),('history-jvp',jvp.fixture),('mhd-work',mhd.fixture),('whole-history',inverse.fixture),('causal-transport',transport.fixture),('causal-mesh',causal.fixture),('native-material',native_material.fixture),('joint',joint.fixture),('history',history.fixture),('tube',tube.fixture),('upstream',upstream.fixture),('material',material.fixture),('receiver',receiver.fixture),('atlas',atlas.fixture),('moving',moving.fixture),('active',active.fixture),('shell',shell.fixture)]):
        path=root/(name+'.json')
        if path.exists():
            if json.loads(path.read_text())!={'family':name,'status':'PASS_CONDITIONAL_FIXTURE'}:raise ValueError('checkpoint')
            continue
        fn();save(path,{'family':name,'status':'PASS_CONDITIONAL_FIXTURE'});new+=1
        rate=new/max(time.monotonic()-start,1e-9)
        print(f'{j+1}/38 family={name} rate={rate:.3f}/s ETA={(37-j)/rate:.1f}s',flush=True)
    signal.alarm(0)
    save(root/'summary.json',{'status':'PASS_CONDITIONAL_FORWARD_FIXTURES','physical_admission':False,'families':38})
if __name__=='__main__':main()
