"""Exact source-ledger negative-control regression; no physical promotion."""
import copy,json,tempfile
from pathlib import Path
from check_engineered_gravity_proof_dag import audit,DEFAULT,LANES

def main():
    original=json.loads(DEFAULT.read_text())
    data=audit(original)
    assert tuple(data)==LANES and len(data)==12
    assert sum(len(x["unpaid"]) for x in data.values())==36
    assert all(x["status"]=="OPEN" for x in data.values())
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        blocked=audit(original,root)
        assert all("MISSING" in x["owners"].values() for x in blocked.values())
        owner=original["w1_source_boundary_welds"]["reciprocal_controller_ward"]["source_owner"]
        p=root/owner;p.parent.mkdir(parents=True);p.write_text("print('PASS symbolically')\n")
        accepted=audit(original,root)["A_shielding"]
        assert len(accepted["owners"][owner])==64 and accepted["status"]=="OPEN"
        # A standalone mathematical fixture must NOT match the pinned original owner.
        assert owner in accepted.get("mismatched_w1_sources",[])
    for which in ("fake_stage","fake_lane","no_owner","repeat_weld","w1_physical_promotion","w1_bad_lane","w1_bad_blob","w2_physical_promotion","w2_wrong_source_pin","w2_flux_promotion","w2_flux_bad_blob","w2_mass_flux_promotion","w2_wall_frame_bad_pin","w2_constraint_family_bad_lane","w2_material_flux_promotion","w2_material_flux_bad_pin","w2_euler_frozen_false_promotion","w2_euler_firstjet_bad_pin","w3_false_promotion","w3_bad_source_pin","w3_bulk_false_promotion","w3_nonlinear_bad_pin","w3_angular_false_payment","w3_angular_source_swap","w3_lapse_false_payment","w3_lapse_bad_pin","w3_noether_false_payment","w3_noether_bad_pin","w3_bianchi_false_payment","w3_bianchi_bad_pin","w35_false_bianchi_completion","w35_fake_principal_source","w35_original_noether_false_payment","w35_original_noether_bad_source","w36_scalar_false_payment","w36_graph_fake_natural_trace","w36_transport_fake_full_IBVP","w36_transport_bad_source","w37_canonical_false_energy","w37_weighted_scattering_bad_source","w38_levelset_false_completion","w38_rank_bad_original_source","w38_wall_israel_false_payment","w38_wall_israel_bad_source","w39_fake_k2_physical","w39_bad_exterior_owner","w39_fake_master_energy","w39_bad_inventory_pin","w4_conflate_actions","w4_fake_repaired_graph","w4_fake_initial_evolution","w4_bad_corrected_source","w5_fake_nonlinear_energy","w5_fake_global_taylor","w5_bad_constraint_pin","w6_fake_nonlinear_graph","w6_fake_corner_variation","w6_bad_mixed_owner","w7_fake_flux_existence","w7_fake_global_time","w7_bad_defect_owner","w7_fake_numeric_evolution","w7_fake_patch_solution","w8_fake_global_match","w8_bad_analytic_source"):
        m=copy.deepcopy(original)
        if which=="fake_stage":m["lanes"]["A_shielding"]["unpaid_stages"].append("PROMOTED")
        elif which=="fake_lane":m["lanes"]["Fake_closure"]={}
        elif which=="no_owner":m["lanes"]["A_shielding"]["owner"]=[]
        elif which=="repeat_weld":m["cross_lane_shared_welds"]["ward_source"].append("A_shielding")
        elif which=="w1_physical_promotion":m["w1_source_boundary_welds"]["tov_mass_traction_israel"]["physical_paid"]=True
        elif which=="w1_bad_lane":m["w1_source_boundary_welds"]["tov_mass_traction_israel"]["lanes"].append("nonexistent_lane")
        elif which=="w1_bad_blob":m["w1_source_boundary_welds"]["tov_mass_traction_israel"]["source_git_blob_sha1"]="not-a-git-blob"
        elif which=="w2_physical_promotion":m["w2_boundary_packets"]["moving_tov_timelike"]["physical_paid"]=True
        elif which=="w2_wrong_source_pin":m["w2_boundary_packets"]["three_source_reverse"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w2_flux_promotion":m["w2_boundary_packets"]["dynamic_tov_flux_israel"]["physical_paid"]=True
        elif which=="w2_flux_bad_blob":m["w2_boundary_packets"]["dynamic_tov_flux_israel"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w2_mass_flux_promotion":m["w2_boundary_packets"]["mass_flux_surface"]["physical_paid"]=True
        elif which=="w2_wall_frame_bad_pin":m["w2_boundary_packets"]["wall_frame_stress_inverse"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w2_constraint_family_bad_lane":m["w2_boundary_packets"]["moving_constraint_family"]["lanes"].append("false_physical_lane")
        elif which=="w2_material_flux_promotion":m["w2_boundary_packets"]["original_material_flux_weld"]["physical_paid"]=True
        elif which=="w2_material_flux_bad_pin":m["w2_boundary_packets"]["original_material_flux_weld"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w2_euler_frozen_false_promotion":m["w2_boundary_packets"]["original_euler_frozen_surface"]["physical_paid"]=True
        elif which=="w2_euler_firstjet_bad_pin":m["w2_boundary_packets"]["original_euler_firstjet"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w3_false_promotion":m["w3_original_action_boundary"]["quadratic_mass_constraint"]["physical_paid"]=True
        elif which=="w3_bad_source_pin":m["w3_original_action_boundary"]["surface_gradient_repair"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w3_bulk_false_promotion":m["w3_original_action_boundary"]["bulk_euler_acceleration"]["physical_paid"]=True
        elif which=="w3_nonlinear_bad_pin":m["w3_original_action_boundary"]["nonlinear_radial_shooting"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w3_angular_false_payment":m["w3_original_action_boundary"]["angular_einstein_timejet"]["physical_paid"]=True
        elif which=="w3_angular_source_swap":m["w3_original_action_boundary"]["angular_einstein_timejet"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w3_lapse_false_payment":m["w3_original_action_boundary"]["differentiated_lapse_exact"]["physical_paid"]=True
        elif which=="w3_lapse_bad_pin":m["w3_original_action_boundary"]["differentiated_lapse_profile"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w3_noether_false_payment":m["w3_original_action_boundary"]["noether_mass_propagation"]["physical_paid"]=True
        elif which=="w3_noether_bad_pin":m["w3_original_action_boundary"]["noether_mass_propagation"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w3_bianchi_false_payment":m["w3_original_action_boundary"]["bianchi_angular_dependency"]["physical_paid"]=True
        elif which=="w3_bianchi_bad_pin":m["w3_original_action_boundary"]["bianchi_angular_dependency"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w35_false_bianchi_completion":m["w3_original_action_boundary"]["bianchi_bidirectional"]["physical_paid"]=True
        elif which=="w35_fake_principal_source":m["w3_original_action_boundary"]["bianchi_principal_symbol_guard"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w35_original_noether_false_payment":m["w3_original_action_boundary"]["original_stress_noether_4d"]["physical_paid"]=True
        elif which=="w35_original_noether_bad_source":m["w3_original_action_boundary"]["original_stress_noether_4d"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w36_scalar_false_payment":m["w3_original_action_boundary"]["original_moving_scalar_energy"]["physical_paid"]=True
        elif which=="w36_graph_fake_natural_trace":m["w3_original_action_boundary"]["strengthened_material_graph_trace"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w36_transport_fake_full_IBVP":m["w3_original_action_boundary"]["moving_weight_transport"]["physical_paid"]=True
        elif which=="w36_transport_bad_source":m["w3_original_action_boundary"]["moving_weight_transport"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w37_canonical_false_energy":m["w3_original_action_boundary"]["canonical_ghy_israel_two_face"]["physical_paid"]=True
        elif which=="w37_weighted_scattering_bad_source":m["w3_original_action_boundary"]["weighted_two_sector_scattering_guard"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w38_levelset_false_completion":m["w3_original_action_boundary"]["original_material_levelset_characteristic"]["physical_paid"]=True
        elif which=="w38_rank_bad_original_source":m["w3_original_action_boundary"]["original_source_israel_scalar_rank"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w38_wall_israel_false_payment":m["w3_original_action_boundary"]["original_wall_mass_israel_propagation"]["physical_paid"]=True
        elif which=="w38_wall_israel_bad_source":m["w3_original_action_boundary"]["original_wall_mass_israel_propagation"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w39_fake_k2_physical":m["w3_original_action_boundary"]["moving_canonical_second_weld"]["physical_paid"]=True
        elif which=="w39_bad_exterior_owner":m["w3_original_action_boundary"]["moving_exterior_master_energy"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w39_fake_master_energy":m["w3_original_action_boundary"]["moving_master_canonical_balance"]["physical_paid"]=True
        elif which=="w39_bad_inventory_pin":m["w3_original_action_boundary"]["existing_owner_gap_reconciliation"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w4_conflate_actions":m["source_action_reconciliation"]["off_background_identical"]=True
        elif which=="w4_fake_repaired_graph":m["w3_original_action_boundary"]["w4_repaired_static_graph"]["physical_paid"]=True
        elif which=="w4_fake_initial_evolution":m["w3_original_action_boundary"]["w4_compatible_initial_data"]["physical_paid"]=True
        elif which=="w4_bad_corrected_source":m["w3_original_action_boundary"]["w4_repaired_radial_action"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w5_fake_nonlinear_energy":m["w3_original_action_boundary"]["w5_fixed_label_singular_symmetrizer"]["physical_paid"]=True
        elif which=="w5_fake_global_taylor":m["w3_original_action_boundary"]["w5_fixed_label_wall_taylor"]["physical_paid"]=True
        elif which=="w5_bad_constraint_pin":m["w3_original_action_boundary"]["w5_fixed_label_constraint_energy"]["checker_git_blob_sha1"]="bad-pin"
        elif which=="w6_fake_nonlinear_graph":m["w3_original_action_boundary"]["w6_commuted_graph"]["physical_paid"]=True
        elif which=="w6_fake_corner_variation":m["w3_original_action_boundary"]["w6_center_corner"]["physical_paid"]=True
        elif which=="w6_bad_mixed_owner":m["w3_original_action_boundary"]["w6_mixed_constraint_graph"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w7_fake_flux_existence":m["w3_original_action_boundary"]["w7_nonlinear_flux_chart"]["physical_paid"]=True
        elif which=="w7_fake_global_time":m["w3_original_action_boundary"]["w7_global_radial_constraints"]["physical_paid"]=True
        elif which=="w7_bad_defect_owner":m["w3_original_action_boundary"]["w7_reconstructed_mass_propagation"]["source_git_blob_sha1"]="bad-pin"
        elif which=="w7_fake_numeric_evolution":m["w3_original_action_boundary"]["w7_global_constraint_numeric"]["physical_paid"]=True
        elif which=="w7_fake_patch_solution":m["w3_original_action_boundary"]["w7_patched_flux_constraint_defects"]["physical_paid"]=True
        elif which=="w8_fake_global_match":m["w3_original_action_boundary"]["w8_analytic_endpoint_normal_form"]["physical_paid"]=True
        else:m["w3_original_action_boundary"]["w8_analytic_endpoint_normal_form"]["source_git_blob_sha1"]="bad-pin"
        try:audit(m)
        except (AssertionError,KeyError):pass
        else:raise AssertionError("admitted "+which)
    print("PASS 12 lanes, 36 unpaid results, source presence nonpromotion, 65 malformed-claim controls")

if __name__=="__main__":main()
