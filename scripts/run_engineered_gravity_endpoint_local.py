"""Local fail-closed engineered-gravity symbolic acceptance runner.

Run on the PR checkout; no CI, no physical or native proof promotion.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

CORE=(
    "check_engineered_gravity_w109_calibrated_budget.py",
    "check_engineered_gravity_w108_cell_budget.py",
    "check_engineered_gravity_w106_subsidiary_source.py",
    "check_engineered_gravity_w105_source_contact.py",
    "check_engineered_gravity_w104_conformal.py",
    "check_engineered_gravity_w103_signed_cone_energy.py",
    "check_engineered_gravity_w102_energy_charts.py",
    "check_engineered_gravity_w101_resonance.py",
    "check_engineered_gravity_w100_matrix_airy.py",
    "check_engineered_gravity_w99_joint_glancing.py",
    "check_engineered_gravity_w99_airy.py",
    "check_engineered_gravity_w99_bulk_interval.py",
    "check_engineered_gravity_w98_coupled_characteristic.py",
    "check_engineered_gravity_w98_bulk_source_jet.py",
    "check_engineered_gravity_w97_outer_subsidiary.py",
    "check_engineered_gravity_w97_source_stress_jet.py",
    "check_engineered_gravity_w96_root_joint.py",
    "check_engineered_gravity_w95_validated_normal.py",
    "check_engineered_gravity_w95_source_compatibility.py",
    "check_engineered_gravity_w94_joint_boundary.py",
    "check_engineered_gravity_w93_f8_normal.py",
    "check_engineered_gravity_w92_adm_wall.py",
    "check_engineered_gravity_w91_reduced_generator.py",
    "check_engineered_gravity_w90_odd_generator.py",
    "check_engineered_gravity_w89_canonical_weld.py",
    "check_engineered_gravity_w88_dipole.py",
    "check_engineered_gravity_w87_angular_coercivity.py",
    "check_engineered_gravity_w86_accessible_geometry.py",
    "check_engineered_gravity_subsidiary_history.py",
    "check_engineered_gravity_w76_carrier_source.py",
    "check_engineered_gravity_w77_excitation.py",
    "check_engineered_gravity_w78_experimental_constraints.py",
    "check_engineered_gravity_w79_experimental_geometry.py",
    "check_engineered_gravity_w80_bilayer.py",
    "check_engineered_gravity_w81_parity.py",
    "check_engineered_gravity_w82_whole_physical.py",
    "check_engineered_gravity_w83_source_selection.py",
    "check_engineered_gravity_w84_active_exterior.py",
    "check_engineered_gravity_w85_terminal_welds.py",
    "check_engineered_gravity_proof_dag.py",
    "check_engineered_gravity_boundary_packet_w2.py",
    "check_engineered_gravity_reciprocal_controller_ward.py",
    "check_engineered_gravity_reciprocal_interface_traction.py",
    "check_engineered_gravity_maxwell_source_work_abi.py",
    "test_engineered_gravity_proof_dag.py",
    "check_engineered_gravity_coarse_to_fine.py",
    "check_engineered_gravity_endpoint_bidi.py",
    "check_engineered_gravity_receiver_inverse.py",
    "check_engineered_gravity_source_receiver_inverse.py",
    "check_engineered_gravity_coupled_radion_material.py",
    "check_engineered_gravity_same_action_geometry.py",
    "check_engineered_gravity_derivative_action.py",
    "check_engineered_gravity_finite_interface.py",
    "check_engineered_gravity_l3_action_boundary.py",
    "check_engineered_gravity_l3_source_geometry.py",
    "check_engineered_gravity_finite_source_families.py",
    "check_engineered_gravity_finite_admissibility.py",
    "check_engineered_gravity_shell_dynamics.py",
    "check_engineered_gravity_general_shell_hybrid.py",
    "check_engineered_gravity_localized_source_action.py",
    "check_engineered_gravity_alternative_mechanisms.py",
    "check_engineered_gravity_static_tensor_constraints.py",
    "check_engineered_gravity_finite_response_history.py",
    "check_engineered_gravity_source_driven.py",
    "check_engineered_gravity_action_contrast.py",
    "check_engineered_gravity_reciprocal_action_shell.py",
    "check_engineered_gravity_smooth_order.py",
    "check_engineered_gravity_axisymmetric_order.py",
    "check_engineered_gravity_cubic_receiver.py",
    "check_engineered_gravity_hopf_receiver.py",
    "check_engineered_gravity_same_source_observers.py",
    "check_engineered_gravity_hopf_full_receiver.py",
    "check_engineered_gravity_hopf_time_receiver.py",
    "check_engineered_gravity_hopf_axial_trajectory.py",
    "check_engineered_gravity_hopf_fourth_jet.py",
    "check_engineered_gravity_quartic_receiver.py",
    "check_engineered_gravity_g3_analytic_radius.py",
    "check_engineered_gravity_g3_split_majorant.py",
    "check_engineered_gravity_g3_weighted_majorant.py",
    "check_engineered_gravity_g3_evolve.py",
    "check_engineered_gravity_g3_domain.py",
    "check_engineered_gravity_g3_harmonic.py",
    "check_engineered_gravity_g3_harmonic_receiver.py",
    "check_engineered_gravity_nonlinear_shell.py",
    "check_engineered_gravity_shell_ward_hessian.py",
    "check_engineered_gravity_shell_compliance.py",
    "check_engineered_gravity_same_endpoint_active.py",
    "check_engineered_gravity_exact_tov.py",
    "check_engineered_gravity_tov_material.py",
    "check_engineered_gravity_l4_budget.py",
    "check_tov_moving_interface.py",
    "check_tov_moving_second_shape.py",
    "check_tov_two_face_canonical_second.py",
    "check_tov_second_israel_shape.py",
    "check_tov_second_order_junction_inverse.py",
    "check_tov_moving_mass_constraint_weld.py",
    "check_tov_spherical_source_israel_abi.py",
    "check_tov_moving_timelike_israel_abi.py",
    "check_tov_dynamic_flux_israel_abi.py",
    "check_tov_mass_flux_surface_closure.py",
    "check_tov_wall_frame_stress_inverse.py",
    "check_tov_moving_constraint_family.py",
    "check_tov_original_material_flux_weld.py",
    "check_tov_original_euler_firstjet_weld.py",
    "check_tov_original_euler_boundary_obstruction.py",
    "check_tov_euler_moving_gradient_repair.py",
    "check_tov_quadratic_constraint_ritz.py",
    "check_tov_bulk_euler_acceleration_inverse.py",
    "check_tov_angular_einstein_timejet.py",
    "check_tov_nonlinear_einstein_euler_shooting.py",
    "check_tov_differentiated_lapse_weld.py",
    "check_tov_differentiated_lapse_profile.py",
    "check_tov_mass_constraint_noether_propagation.py",
    "check_tov_bianchi_angular_dependency.py",
    "check_tov_bianchi_bidirectional_propagation.py",
    "check_tov_bianchi_principal_symbol_guard.py",
    "check_tov_original_stress_noether_4d.py",
    "check_tov_material_moving_energy_weld.py",
    "check_tov_weighted_graph_trace_weld.py",
    "check_tov_moving_weight_transport.py",
    "check_tov_canonical_interface_energy_weld.py",
    "check_tov_weighted_interface_scattering_guard.py",
    "check_tov_material_levelset_characteristic_abi.py",
    "check_tov_source_boundary_rank_weld.py",
    "check_tov_original_moving_israel_propagation.py",
    "check_tov_moving_canonical_second_weld.py",
    "check_tov_moving_exterior_master_energy.py",
    "check_tov_moving_master_canonical_balance.py",
    "check_tov_w39_existing_owners_audit.py",
    "check_tov_repaired_radial_action_weld.py",
    "check_tov_material_coordinate_evolution.py",
    "check_tov_fixed_label_singular_symmetrizer.py",
    "check_tov_fixed_label_constraint_energy.py",
    "check_tov_fixed_label_wall_taylor.py",
    "check_tov_fixed_label_commuted_graph.py",
    "check_tov_fixed_label_center_corner.py",
    "check_tov_fixed_label_mixed_constraint_graph.py",
    "check_tov_nonlinear_flux_chart.py",
    "check_tov_global_radial_constraints.py",
    "check_tov_reconstructed_mass_propagation.py",
    "check_tov_global_constraint_reconstruction_numeric.py",
    "check_tov_patched_flux_constraint_defects.py",
    "check_tov_analytic_endpoint_normal_form.py",
    "check_tov_prepared_global_radial_weld.py",
    "check_tov_common_nonlinear_graph_energy.py",
    "check_tov_analytic_vacuum_trace_range.py",
    "check_tov_rh_harmonic_causal_weld.py",
    "check_tov_mixed_volterra_continuation.py",
    "check_tov_compatible_germ_density.py",
    "check_tov_common_domain_picard.py",
    "check_tov_all_parity_principal_transmission.py",
    "check_tov_triadic_trace_6plus4.py",
    "check_tov_moved_material_surface_symbol.py",
    "check_tov_conformal_surface_reduction.py",
    "check_tov_constraint_kk_surface_completion.py",
    "check_tov_reduced_phase_causal_repair.py",
    "check_tov_boost_strain_gradient_completion.py",
    "check_engineered_gravity_global_g3_g4.py",
    "check_engineered_gravity_global_seed_enclosure.py",
    "check_tov_curved_adm_tt_hessian.py",
    "check_f8_original_radial_graph_projection.py",
    "check_f8_mode3_receiver_dual.py",
    "check_f8_mode3_actual_receiver_dual.py",
    "check_f8_mode3_coupled_cfl.py",
    "check_tov_wall_fuchsian_weld.py",
    "check_engineered_gravity_coarse_action.py",
    "check_engineered_gravity_original_history_receiver.py",
    "check_tov_original_radial_history.py",
    "check_f8_original_all_sector_packet.py",
    "check_tov_repaired_static_graph_domain.py",
    "check_tov_repaired_compatible_initial_data.py",
    "check_tov_repaired_noether_receiver_closure.py",
    "check_tov_constrained_mass_hessian.py",
    "check_tov_causal_constitutive_repair.py",
    "check_tov_radial_dynamics.py",
    "check_tov_graph_trace.py",
    "check_tov_causal_tube_and_junction.py",
    "check_tov_axial_rotation_harmonics.py",
    "check_tov_axial_frame_dragging.py",
    "check_tov_covariant_matter_hessian.py",
    "check_tov_einstein_harmonic_jets.py",
    "check_tov_harmonic_gauge_boundary.py",
    "check_tov_master_trace_reconstruction.py",
    "check_tov_vacuum_master_oracle.py",
    "check_tov_axial_constraint_inverse.py",
    "check_tov_axial_master_flux.py",
    "check_tov_polar_hamiltonian.py",
    "check_tov_polar_master_flux.py",
    "check_tov_polar_york.py",
    "check_tov_global_york_axial_shear.py",
    "check_tov_axial_spatial_action.py",
    "check_tov_conformal_mass_second_variation.py",
    "check_tov_conformal_monopole_inverse.py",
    "check_tov_polar_conformal_trial.py",
    "check_tov_polar_coupled_trial.py",
    "check_tov_polar_projection_normalization.py",
    "check_tov_polar_ritz_search.py",
    "check_tov_polar_localization_sweep.py",
)
RECEIPT_CHECKS=frozenset((
    "check_engineered_gravity_w109_calibrated_budget.py",
    "check_engineered_gravity_w108_cell_budget.py",
    "check_engineered_gravity_w106_subsidiary_source.py",
    "check_engineered_gravity_w105_source_contact.py",
    "check_engineered_gravity_w104_conformal.py",
    "check_engineered_gravity_w103_signed_cone_energy.py",
    "check_engineered_gravity_w102_energy_charts.py",
    "check_engineered_gravity_w101_resonance.py",
    "check_engineered_gravity_w100_matrix_airy.py",
    "check_engineered_gravity_w99_joint_glancing.py",
    "check_engineered_gravity_w99_airy.py",
    "check_engineered_gravity_w99_bulk_interval.py",
    "check_engineered_gravity_w98_coupled_characteristic.py",
    "check_engineered_gravity_w98_bulk_source_jet.py",
    "check_engineered_gravity_w97_outer_subsidiary.py",
    "check_engineered_gravity_w97_source_stress_jet.py",
    "check_engineered_gravity_w96_root_joint.py",
    "check_engineered_gravity_w95_validated_normal.py",
    "check_engineered_gravity_w95_source_compatibility.py",
    "check_engineered_gravity_w94_joint_boundary.py",
    "check_engineered_gravity_w93_f8_normal.py",
    "check_engineered_gravity_w92_adm_wall.py",
    "check_engineered_gravity_w91_reduced_generator.py",
    "check_engineered_gravity_w90_odd_generator.py",
    "check_engineered_gravity_w89_canonical_weld.py",
    "check_engineered_gravity_w88_dipole.py",
    "check_engineered_gravity_w87_angular_coercivity.py",
    "check_engineered_gravity_w86_accessible_geometry.py",
    "check_engineered_gravity_subsidiary_history.py",
    "check_engineered_gravity_w80_bilayer.py",
    "check_engineered_gravity_w81_parity.py",
    "check_engineered_gravity_w82_whole_physical.py",
    "check_engineered_gravity_w83_source_selection.py",
    "check_engineered_gravity_w84_active_exterior.py",
    "check_engineered_gravity_w85_terminal_welds.py",
))
DONORS=(
    "check_kk_radion_reduced_action.py",
    "check_kk_radion_spherical_match.py",
    "check_kk_coupled_radion_magnetic_5d.py",
    "check_kk_maxwell_first_integral_radion_source.py",
    "check_kk_sc_radion_braking_reduction.py",
    "check_kk_rebco_vortex_screening_maxcut.py",
    "check_kk_chameleon_material_contrast.py",
    "check_kk_rectified_leggett_rqu_ghz.py",
    "check_kk_source_matching_gate.py",
    "check_kk_same_action_stress.py",
    "check_kk_casimir_bidi_consumer.py",
    "check_kk_jordan_sourced_sphere.py",
    "check_sc_coherent_braking_same_source_dynamics.py",
)
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--donors",action="store_true")
    p.add_argument("--timeout",type=int,default=90)
    p.add_argument("--work",type=Path,default=Path(".local-engineered-gravity"))
    p.add_argument("--resume",action="store_true")
    p.add_argument("--only",action="append",default=[])
    p.add_argument("--w69-archive",type=Path,help="Exact historical W69 ZIP; default is repository artifact path")
    p.add_argument("--native-histories",action="store_true",help="Opt in to original G3/G4 finite captures and pinned downstream consumers")
    p.add_argument("--f8-source",type=Path,help="Original complete source.npz for independent W95 source-side receiver (otherwise controls only)")
    args=p.parse_args()
    if args.timeout<=0: raise ValueError("positive timeout required")
    root=Path(__file__).resolve().parent
    work=args.work.resolve(); work.mkdir(parents=True,exist_ok=True)
    ledger=work/"ledger.json"
    # Native finite capture/receiver stages reuse literal W13.1/W86 owners.
    # These are not continuum or physical acceptance. All required inputs and
    # outputs are hash-bound; an analytic-only consumer cannot satisfy them.
    native={}
    if args.native_histories:
        for lane in ("G3","G4"):
            prefix="native_"+lane.lower()
            meta=work/(prefix+".json"); raw=meta.with_suffix(".npz")
            native[prefix+"_capture"]=("check_engineered_gravity_original_history_receiver.py",
                ["--lane",lane,"--n","9","--R",".25","--steps","2","--dt",".002","--output",str(meta)],[],[meta,raw],[])
            out=work/(prefix+"_subsidiary.json")
            native[prefix+"_subsidiary"]=("check_engineered_gravity_subsidiary_history.py",
                ["--history",str(meta),"--receipt",str(out)],[meta,raw],[out],[prefix+"_capture"])
            if lane=="G4":
                out=work/(prefix+"_exchange.npz")
                native[prefix+"_exchange"]=("check_engineered_gravity_g4_history_exchange.py",
                    [str(meta),"--output",str(out)],[meta,raw],[out],[prefix+"_capture"])
    names=CORE+(DONORS if args.donors else ())+tuple(native)
    if len(names)!=len(set(names)):raise ValueError("duplicate checker registrations")
    if args.only:
        unknown=set(args.only)-set(names)
        if unknown: raise SystemExit("unknown checks: "+str(sorted(unknown)))
        names=tuple(n for n in names if n in args.only)
    # Pin all tracked checkout bytes via git status + tree identity;
    # refuse resume across dirty or changed checkouts.
    repo=root.parent
    def git(*cmd):
        return subprocess.check_output(["git",*cmd],cwd=repo,text=True).strip()
    identity={"head":git("rev-parse","HEAD"),"dirty":git("status","--porcelain","--untracked-files=no"),"python":sys.version,"timeout":args.timeout}
    archive=(args.w69_archive or repo/"Artifacts/engineered-gravity/W69_radial_replay_receipts.zip").resolve()
    archive_checks={"check_engineered_gravity_w88_dipole.py","check_engineered_gravity_w89_canonical_weld.py"}
    if archive_checks.intersection(names):
        identity["w69_archive_sha256"]=hashlib.sha256(archive.read_bytes()).hexdigest() if archive.is_file() else None
    if args.f8_source is not None:
        source=args.f8_source.resolve()
        if not source.is_file():raise SystemExit("missing original F8 source packet")
        identity["f8_source_sha256"]=hashlib.sha256(source.read_bytes()).hexdigest()
    if args.resume and identity["dirty"]: raise SystemExit("resume requires clean tracked checkout")
    old=json.loads(ledger.read_text()) if args.resume and ledger.exists() else {}
    if old and old.get("identity")!=identity: raise SystemExit("stale ledger identity; use new work directory")
    records=old.get("checks",{})
    def save():
        temp=ledger.with_suffix(".tmp")
        temp.write_text(json.dumps({"identity":identity,"checks":records,"scope":"symbolic/finite only; physical/native open"},indent=2,sort_keys=True))
        temp.replace(ledger)
    failures=[]
    for name in names:
        owner,extra,inputs,outputs,deps=native.get(name,(name,[],[],[],[]))
        path=root/owner; digest=hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
        def hashes(paths):
            return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None for p in paths}
        input_hashes=hashes(inputs); output_hashes=hashes(outputs)
        native_ready=all(v is not None for v in input_hashes.values()) and all(records.get(dep,{}).get("status")=="PASS" for dep in deps if dep in names)
        log=work/(name+".log")
        receipt=work/(name+".receipt.json") if name in RECEIPT_CHECKS else None
        prev=records.get(name,{})
        receipt_ok=receipt is None or (receipt.is_file() and hashlib.sha256(receipt.read_bytes()).hexdigest()==prev.get("receipt_sha256"))
        native_ok=(name not in native or (native_ready and prev.get("input_hashes")==input_hashes
                    and prev.get("output_hashes")==output_hashes and all(v is not None for v in output_hashes.values())))
        if args.resume and native_ok and receipt_ok and digest and prev.get("sha256")==digest and prev.get("status")=="PASS" and log.is_file() and hashlib.sha256(log.read_bytes()).hexdigest()==prev.get("log_sha256"):
            print(name,"RESUMED PASS",flush=True);continue
        rec={"sha256":digest,"status":"BLOCKED" if digest is None else "RUNNING"}
        records[name]=rec;save()
        if name in native:
            rec["input_hashes"]=input_hashes
            rec["scope"]="finite original-owner history only"
            if not native_ready:
                rec.update(status="BLOCKED",reason="required native capture missing or selected upstream stage not PASS")
                save();print(name,rec["status"],flush=True);failures.append(name);continue
        if name in archive_checks and identity["w69_archive_sha256"] is None:
            rec.update(status="BLOCKED",reason="missing exact W69 replay archive")
            save();print(name,rec["status"],flush=True);failures.append(name);continue
        if digest is not None:
            command=[sys.executable,str(path)]+extra
            for output in outputs:output.unlink(missing_ok=True)
            if receipt is not None:
                receipt.unlink(missing_ok=True)
                command.extend(["--receipt",str(receipt)])
            if name in archive_checks:command.extend(["--archive",str(archive)])
            if name=="check_engineered_gravity_w97_outer_subsidiary.py":command.append("--owner")
            if name=="check_engineered_gravity_w95_source_compatibility.py":
                rec["scope"]="source-only diagnostics" if args.f8_source is not None else "manufactured controls only; actual F8 source not supplied"
                if args.f8_source is not None:command.extend(["--source",str(source)])
            if name=="check_engineered_gravity_w94_joint_boundary.py":
                # Consume the exact committed historical W93 receipt, not a
                # fresh machine-dependent floating point root locator result.
                import base64,gzip
                src=repo/"Artifacts/engineered-gravity/w93_f8_normal_local_receipt_20261204.json.gz.b64"
                seed=work/"w93-retained-seed.json"
                try:
                    raw=gzip.decompress(base64.b64decode(src.read_bytes(),validate=False))
                    if hashlib.sha256(raw).hexdigest()!="530ddf4691ca83bcd4f24819e67bccf2633e8cac0c672f0f929bf7cc642fe55a":
                        raise ValueError("W93 retained seed hash mismatch")
                    seed.write_bytes(raw)
                    rec["seed_sha256"]=hashlib.sha256(raw).hexdigest()
                    command.extend(["--w93-receipt",str(seed)])
                except (OSError,ValueError,EOFError) as exc:
                    rec.update(status="BLOCKED",reason=str(exc))
                    save();print(name,rec["status"],flush=True);failures.append(name);continue

            with log.open("w") as out:
                try:
                    result=subprocess.run(command,cwd=root,stdout=out,stderr=subprocess.STDOUT,timeout=args.timeout,env={**os.environ,"OPENBLAS_NUM_THREADS":"1","PYTHONDONTWRITEBYTECODE":"1"})
                    rec.update(status="PASS" if result.returncode==0 else "FAIL",exit_code=result.returncode)
                except subprocess.TimeoutExpired: rec.update(status="TIMEOUT")
                except OSError as exc: rec.update(status="BLOCKED",reason=str(exc))
            rec["log_sha256"]=hashlib.sha256(log.read_bytes()).hexdigest()
            if name in native and rec["status"]=="PASS":
                rec["output_hashes"]=hashes(outputs)
                if any(v is None for v in rec["output_hashes"].values()):
                    rec.update(status="FAIL",reason="missing required native stage output")
            if receipt is not None and rec["status"]=="PASS":
                if not receipt.is_file():rec.update(status="FAIL",reason="missing required receipt")
                else:rec["receipt_sha256"]=hashlib.sha256(receipt.read_bytes()).hexdigest()
        save();print(name,rec["status"],flush=True)
        if rec["status"]!="PASS":failures.append(name)
    if failures: raise SystemExit("FAIL: "+", ".join(failures))
    print("PASS selected symbolic/finite owner stages; NOT physical or continuum certification")
if __name__=="__main__": main()
