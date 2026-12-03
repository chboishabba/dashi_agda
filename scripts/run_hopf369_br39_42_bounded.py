#!/usr/bin/env python3
"""BR39–111 bounded local acceptance, no CI, no shell or OpenBLAS requirement.

Each original checker is a separate <=90-second subprocess. Receipt identity
includes *source digests*, Python version and argument vector. Failures/timeouts
are retained, never recorded as PASS. Completed matching cases are skipped.
No script is executed merely by importing this module.

Usage:
 python scripts/run_hopf369_br39_42_bounded.py --part frontier --output /tmp/hopf-receipts\n python scripts/run_hopf369_br39_42_bounded.py --part closure --output /tmp/hopf-receipts\n python scripts/run_hopf369_br39_42_bounded.py --part fast --output /tmp/hopf-receipts
 python scripts/run_hopf369_br39_42_bounded.py --part heavy --output /tmp/hopf-receipts
 python scripts/run_hopf369_br39_42_bounded.py --part all --output /tmp/hopf-receipts

The native Agda kernel must be executed separately; script PASS != kernel PASS.
"""
import argparse, hashlib, json, os, subprocess, sys, time
from pathlib import Path

ROOT=Path(__file__).resolve().parent.parent
SCRIPTS=ROOT/"scripts"
PARTS={
  "fast":[
    ("BR39", "check_hopf369_br39_physical_cutoff.py",()),
    ("BR40.time","check_hopf369_br40_physical_time_weld.py",("--part","time")),
    ("BR40.trace","check_hopf369_br40_physical_time_weld.py",("--part","trace")),
    ("BR40.subsidiary","check_hopf369_br40_physical_time_weld.py",("--part","subsidiary")),
    ("BR40.graph","check_hopf369_br40_physical_time_weld.py",("--part","graph")),
    ("BR40.projector.small","check_hopf369_br40_variable_projector_transport.py",("--part","small")),
    ("BR41.work","check_hopf369_br41_signed_wall_work_budget.py",()),
    ("BR41.holonomy","check_hopf369_br41_normal_holonomy_projection.py",()),
    ("BR42.energy","check_hopf369_br42_physical_energy_restart.py",()),
    ("BR43.trace.warp","check_hopf369_br43_two_sided_trace.py",("--sector","warp")),
    ("BR43.trace.loss","check_hopf369_br43_two_sided_trace.py",("--sector","loss")),
    ("BR43.charge","check_hopf369_br43_trace_energy_weld.py",()),
    ("BR44.two_level","check_hopf369_br44_two_level_energy.py",()),
    ("BR45.coefficient_growth","check_hopf369_br45_coefficient_growth.py",()),
    ("BR45.energy_ledger","check_hopf369_br45_differentiated_br4.py",("--sector","ledger")),
    ("BR48.adm_collar","check_hopf369_br48_adm_boundary_geometry.py",("--part","collar")),
    ("BR48.shift_guard","check_hopf369_br48_adm_boundary_geometry.py",("--part","shift")),
    ("BR49.graph","check_hopf369_br49_moving_wall_conormal.py",("--part","graph")),
    ("BR49.channels","check_hopf369_br49_moving_wall_conormal.py",("--part","channels")),
    ("BR50.wall_source","check_hopf369_br50_material_energy_weld.py",("--part","source")),
    ("BR51.defect_algebra","check_hopf369_br51_graph_defect_budget.py",("--part","algebra")),
    ("BR51.defect_budget","check_hopf369_br51_graph_defect_budget.py",("--part","budget")),
    ("BR51.defect_channels","check_hopf369_br51_graph_defect_budget.py",("--part","channels")),
    ("BR52.negative","check_hopf369_br52_all_order_material_flux.py",("--part","negative")),
    ("BR53.small","check_hopf369_br53_physical_bianchi_factor.py",("--part","small")),
    ("BR54.negative","check_hopf369_br54_mixed_material_tame.py",("--part","negative")),
    ("BR55.curved","check_hopf369_br55_curved_bianchi_source.py",("--part","curved")),
    ("BR55.boundary","check_hopf369_br55_curved_bianchi_source.py",("--part","boundary")),
    ("BR56.energy","check_hopf369_br56_tame_graph_energy.py",("--part","energy")),
    ("BR56.refusal","check_hopf369_br56_tame_graph_energy.py",("--part","refusal")),
    ("BR57.constants","check_hopf369_br57_curvature_normal_inverse.py",("--part","constants")),
    ("BR59.flat","check_hopf369_br59_full_moving_israel_geometry.py",("--part","flat")),
    ("BR59.warped","check_hopf369_br59_full_moving_israel_geometry.py",("--part","warped")),
    ("BR59.shift","check_hopf369_br59_full_moving_israel_geometry.py",("--part","shift")),
    ("BR60.shape_negative","check_hopf369_br60_moving_israel_frechet.py",("--part","negative")),
    ("BR61.junction","check_hopf369_br61_two_face_nonlinear_israel.py",("--part","rows")),
    ("BR61.unmatched","check_hopf369_br61_two_face_nonlinear_israel.py",("--part","refusal")),
    ("BR62.codazzi","check_hopf369_br62_israel_codazzi_rank.py",()),
    ("BR63.eta","check_hopf369_br63_nonlinear_israel_inverse.py",("--part","reference")),
    ("BR63.moving","check_hopf369_br63_nonlinear_israel_inverse.py",("--part","moving")),
    ("BR63.null","check_hopf369_br63_nonlinear_israel_inverse.py",("--part","source")),
    ("BR64.bidi","check_hopf369_br64_full_israel_optical_bidi.py",("--part","bidi")),
    ("BR64.negative","check_hopf369_br64_full_israel_optical_bidi.py",("--part","negative")),
    ("BR65.geometry","check_hopf369_br65_optical_geometric_israel_weld.py",("--part","geometry")),
    ("BR65.reference","check_hopf369_br65_optical_geometric_israel_weld.py",("--part","reference")),
    ("BR66.mean","check_hopf369_br66_nonzero_mean_israel_weld.py",()),
    ("BR67.coeff","check_hopf369_br67_eighth_order_israel_source.py",("--part","coeff")),
    ("BR68.gauge","check_hopf369_br68_physical_gauge_mean.py",("--part","gauge")),
    ("BR68.mean","check_hopf369_br68_physical_gauge_mean.py",("--part","mean")),
    ("BR69.tower","check_hopf369_br69_physical_gauge_mean_tower.py",("--part","all")),
    ("BR70.frame","check_hopf369_br70_moving_gauge_frame.py",("--part","frame")),
    ("BR70.shift","check_hopf369_br70_moving_gauge_frame.py",("--part","shift")),
    ("BR70.negative","check_hopf369_br70_moving_gauge_frame.py",("--part","negative")),
    ("BR71.physical","check_hopf369_br71_full_physical_de_rows.py",("--part","all")),
    ("BR73.algebra","check_hopf369_br73_adm_normal_energy.py",("--part","algebra")),
    ("BR73.negative","check_hopf369_br73_adm_normal_energy.py",("--part","negative")),
    ("BR73.channels","check_hopf369_br73_adm_normal_energy.py",("--part","channels")),
    ("BR74.jet","check_hopf369_br74_nonlinear_graph_codazzi.py",("--part","jet")),
    ("BR74.rank","check_hopf369_br74_nonlinear_graph_codazzi.py",("--part","rank")),
    ("BR75.algebra","check_hopf369_br75_nonlinear_graph_gauss.py",("--part","algebra")),
    ("BR75.refusal","check_hopf369_br75_nonlinear_graph_gauss.py",("--part","refusal")),
    ("BR76.moving","check_hopf369_br76_adm_moving_energy_flux.py",("--part","moving")),
    ("BR77.decomposition","check_hopf369_br77_wall_flux_coercivity.py",("--part","decomposition")),
    ("BR77.sharp","check_hopf369_br77_wall_flux_coercivity.py",("--part","sharp")),
    ("BR77.channels","check_hopf369_br77_wall_flux_coercivity.py",("--part","channels")),
    ("BR77.negative","check_hopf369_br77_wall_flux_coercivity.py",("--part","negative")),
    *[(f"BR78.{part}","check_hopf369_br78_tension_bianchi_ward.py",("--part",part)) for part in ("vacuum","matter","symbol","negative")],
  ],
  "heavy":[
    *[(f"BR{k}.{part}","check_hopf369_br175_177_reflection_radial.py",("--part",part)) for k,part in ((175,"split"),(176,"paired"),(177,"radial"))],
    *[(f"BR{k}.{part}","check_hopf369_br172_174_joint.py",("--part",part)) for k,part in ((172,"atomic"),(173,"inverse"),(174,"wall"))],
    *[(f"BR{k}.{part}","check_hopf369_br169_171_bound_trace.py",("--part",part)) for k,part in ((169,"pauli"),(170,"shell"),(171,"grazing"))],
    *[(f"BR{k}.{part}","check_hopf369_br165_168_parallel.py",("--part",part)) for k,part in ((165,"donor"),(166,"spin"),(167,"symbol"),(168,"region"))],
    *[(f"BR{k}.{part}","check_hopf369_br161_164_parallel.py",("--part",part)) for k,part in ((161,"york"),(162,"atomic"),(163,"pauli"),(164,"cartan"))],
    *[(f"BR{k}.{part}","check_hopf369_br157_160_parallel.py",("--part",part)) for k,part in ((157,"ls"),(158,"residual"),(159,"frames"),(160,"quadrupole"))],
    *[(f"BR{k}.{part}","check_hopf369_br154_156_atomic.py",("--part",part)) for k,part in ((154,"chars"),(155,"lane"),(156,"coulomb"))],
    *[(f"BR{k}.{part}","check_hopf369_br150_153_parallel.py",("--part",part)) for k,part in ((150,"trace"),(151,"optics"),(152,"york"),(153,"leech"))],
    *[(f"BR{k}.{part}","check_hopf369_br146_149_parallel.py",("--part",part)) for k,part in ((146,"normal"),(147,"optical"),(148,"rmhd"),(149,"observer"))],
    *[(f"BR{k}.{part}","check_hopf369_br143_145_parallel.py",("--part",part)) for k,part in ((143,"trace"),(144,"tides"),(145,"quotient"))],
    *[(f"BR{k}.{part}","check_hopf369_br140_142_F_surface_cartan.py",("--part",part)) for k,part in ((140,"jump"),(141,"shear"),(142,"transport"))],
    *[(f"BR{k}.{part}","check_hopf369_br136_139_F_variable_subsidiary.py",("--part",part)) for k,part in ((136,"mean"),(137,"current"),(138,"torsion"),(139,"trace"))],
    *[(f"BR{k}.{part}","check_hopf369_br132_135_F_bianchi_cartan.py",("--part",part)) for k,part in ((132,"graph"),(133,"wall"),(134,"exterior"),(135,"cartan"))],
    *[(f"BR{k}.{part}","check_hopf369_br128_131_F_curvature_development.py",("--part",part)) for k,part in ((128,"material"),(129,"defect"),(130,"weighted"),(131,"cartan"))],
    *[(f"BR{k}.{part}","check_hopf369_br124_127_F_gauss_weyl.py",("--part",part)) for k,part in ((124,"gauss"),(125,"electric"),(126,"split"),(127,"riccati"))],
    *[(f"BR{k}.{part}","check_hopf369_br120_123_F_source_transport.py",("--part",part)) for k,part in ((120,"jump"),(121,"chart"),(122,"commutator"),(123,"null"))],
    *[(f"BR{k}.{part}","check_hopf369_br116_119_F_structured_scale.py",("--part",part)) for k,part in ((116,"ak"),(117,"shear"),(118,"foliation"),(119,"robin"))],
    *[(f"BR{k}.{part}","check_hopf369_br112_115_F_finite_generator.py",("--part",part)) for k,part in ((112,"graph"),(113,"reference"),(114,"finite"),(115,"neumann"))],
    *[(f"BR{k}.{part}","check_hopf369_br108_111_F_wave_adapted_lift.py",("--part",part)) for k,part in ((108,"lift"),(109,"joint"),(110,"glancing"),(111,"naturality"))],
    *[(f"BR{k}.{part}","check_hopf369_br104_107_F_curved_wall_wave.py",("--part",part)) for k,part in ((104,"normal"),(105,"wall"),(106,"tau"),(107,"trace"))],
    *[(f"BR{k}.{part}","check_hopf369_br100_103_F_normal_inverse.py",("--part",part)) for k,part in ((100,"normal"),(101,"jacobian"),(102,"energy"),(103,"warp"))],
    ("BR96.reflection","check_hopf369_br96_99_continuous_gauge.py",("--part","reflection")),
    *[(f"BR97.{part}.{sector}","check_hopf369_br96_99_continuous_gauge.py",("--part",part,"--sector",sector)) for part in ("rest","ray") for sector in ("metric","gauge")],
    ("BR97.finite","check_hopf369_br96_99_continuous_gauge.py",("--part","finite")),
    ("BR98.energy","check_hopf369_br96_99_continuous_gauge.py",("--part","energy")),
    ("BR99.warp","check_hopf369_br96_99_continuous_gauge.py",("--part","warp")),
    *[(f"BR{k}.{part}","check_hopf369_br92_95_folded_subsidiary.py",("--part",part)) for k,part in ((92,"bianchi"),(93,"fold"),(94,"energy"),(95,"symbol"))],
    ("BR89.algebra","check_hopf369_br89_91_warped_cotton_weld.py",("--part","algebra")),
    *[(f"BR89.{sector}.{k}","check_hopf369_br89_91_warped_cotton_weld.py",("--part","warp","--sector",sector,"--sample",str(k))) for sector in ("metric","gauge") for k in range(3)],
    ("BR90.jump","check_hopf369_br89_91_warped_cotton_weld.py",("--part","jump")),
    ("BR91.cotton","check_hopf369_br89_91_warped_cotton_weld.py",("--part","cotton")),
    ("BR85.geometry","check_hopf369_br85_88_geometric_weld.py",("--part","BR85")),
    ("BR86.energy","check_hopf369_br85_88_geometric_weld.py",("--part","BR86")),
    *[(f"BR87.{a}.{b}","check_hopf369_br85_88_geometric_weld.py",("--part","BR87","--allocation",a,"--sector",b)) for a in ("D","E") for b in ("metric","gauge")],
    ("BR88.projector","check_hopf369_br85_88_geometric_weld.py",("--part","BR88")),
    *[(f"BR82.{part}","check_hopf369_br82_glancing_loss.py",("--part",part)) for part in ("algebra","growth","refusal")],
    *[(f"BR83.{part}","check_hopf369_br83_full_5d_energy_current.py",("--part",part)) for part in ("full","channels","moving","negative")],
    *[(f"BR84.{part}","check_hopf369_br84_bn_wall_corner.py",("--part",part)) for part in ("corner","inverse","negative")],
    ("BR79.initial","check_hopf369_br79_bn_adm_initial_bridge.py",("--part","cauchy")),
    ("BR79.momentum","check_hopf369_br79_bn_adm_initial_bridge.py",("--part","momentum")),
    ("BR79.owners","check_hopf369_br79_bn_adm_initial_bridge.py",("--part","owners")),
    ("BR80.current","check_hopf369_br80_adm_energy_current.py",("--part","current")),
    ("BR80.stress","check_hopf369_br80_adm_energy_current.py",("--part","stress")),
    ("BR80.source","check_hopf369_br80_adm_energy_current.py",("--part","source")),
    ("BR80.refusal","check_hopf369_br80_adm_energy_current.py",("--part","refusal")),
    *[(f"BR81.{p}","check_hopf369_br81_existing_ak_bn_lapse_bridge.py",("--part",p)) for p in ("reference","lapse","junction","refusal")],
    ("BR74.graph","check_hopf369_br74_nonlinear_graph_codazzi.py",("--part","graph")),
    ("BR75.sample","check_hopf369_br75_nonlinear_graph_gauss.py",("--part","sample")),
    ("BR76.formula","check_hopf369_br76_adm_moving_energy_flux.py",("--part","formula")),
    ("BR76.channels","check_hopf369_br76_adm_moving_energy_flux.py",("--part","channels")),
    *[(f"BR72.{alloc}.{k}","check_hopf369_br72_unified_eighth_order_boundary.py",("--allocation",alloc,"--order",str(k))) for alloc in ("D","E") for k in range(9)],
    ("BR67.physical","check_hopf369_br67_eighth_order_israel_source.py",("--part","physical")),
    *[(f"BR60.K.{i}","check_hopf369_br60_moving_israel_frechet.py",("--part","component","--index",str(i))) for i in range(10)],
    ("BR52.metric","check_hopf369_br52_all_order_material_flux.py",("--part","metric")),
    ("BR52.gauge","check_hopf369_br52_all_order_material_flux.py",("--part","gauge")),
    ("BR53.physical","check_hopf369_br53_physical_bianchi_factor.py",("--part","physical")),
    *[(f"BR54.{sector}.{multi}","check_hopf369_br54_mixed_material_tame.py",("--part",sector,"--multi",multi)) for sector in ("metric","gauge") for multi in ("2,2,2,2","8,0,0,0","0,8,0,0","0,0,0,8","4,2,1,1")],
    ("BR55.flat","check_hopf369_br55_curved_bianchi_source.py",("--part","flat")),
    ("BR56.coeff","check_hopf369_br56_tame_graph_energy.py",("--part","coeff")),
    *[(f"BR57.normal.{k}","check_hopf369_br57_curvature_normal_inverse.py",("--part","channel","--component",str(k))) for k in range(16)],
    *[(f"BR58.{sector}.{alloc}","check_hopf369_br58_material_boundary_jets.py",("--sector",sector,"--allocation",alloc)) for sector in ("metric","gauge") for alloc in ("D","E")],
    ("BR48.variable_source","check_hopf369_br48_adm_boundary_geometry.py",("--part","source")),
    *[(f"BR47.{sector}.{alloc}.{k}","check_hopf369_br47_boundary_hierarchy.py",("--sector",sector,"--allocation",alloc,"--order",str(k))) for sector in ("metric","gauge") for alloc in ("D","E") for k in range(9)],
    *[(f"BR45.metric.{k}","check_hopf369_br45_differentiated_br4.py",("--sector","metric","--component",str(k))) for k in range(15)],
    *[(f"BR45.gauge.{k}","check_hopf369_br45_differentiated_br4.py",("--sector","gauge","--component",str(k))) for k in range(5)],
    *[(f"BR46.bianchi.{k}","check_hopf369_br46_bianchi_source_weld.py",("--component",str(k))) for k in range(5)],
    ("BR43.trace.metric","check_hopf369_br43_two_sided_trace.py",("--sector","metric")),
    ("BR43.trace.gauge","check_hopf369_br43_two_sided_trace.py",("--sector","gauge")),
    ("BR40.projector.physical","check_hopf369_br40_variable_projector_transport.py",("--part","physical")),
    *[(f"BR40.warp.covector.{k}","check_hopf369_br40_warped_connection.py",
       ("--sector","covector","--index",str(k))) for k in range(5)],
    *[(f"BR40.warp.tensor.{k}","check_hopf369_br40_warped_connection.py",
       ("--sector","tensor","--index",str(k))) for k in range(25)],
    ("BR40.warp.scalar","check_hopf369_br40_warped_connection.py",
     ("--sector","scalar","--index","0")),
  ]
}

# Terminal source checks, independently checkpointed.
PARTS["terminal"]=[
 ("BR178.symbol","check_hopf369_br178_180_cartan_radial.py",("--part","symbol")),
 ("BR180.radial","check_hopf369_br178_180_cartan_radial.py",("--part","radial")),
 *[(f"BR181185.{p}","check_hopf369_br181_185_terminal_bridges.py",("--part",p)) for p in ("cartan","radial","shell","observables","material")],
 ("BR186.shell","check_hopf369_br186_interacting_shell.py",()),
 ("BR187.atomic","check_hopf369_br187_188_full_shell_lifespan.py",("--part","atomic")),
 ("BR188.lifespan","check_hopf369_br187_188_full_shell_lifespan.py",("--part","lifespan")),
]

PARTS["terminal"] += [(f"BR189191.{p}","check_hopf369_br189_191_endpoint_bounds.py",("--part",p)) for p in ("g3","g4","cartan")]

PARTS["terminal"] += [(f"BR192196.{p}","check_hopf369_br192_196_source_endpoint.py",("--part",p)) for p in ("cartan","g3","g4","material","monster")]

PARTS["terminal"] += [(f"BR197201.{p}","check_hopf369_br197_201_terminal_welds.py",("--part",p)) for p in ("cartan","marked","analytic","primitive","receiver")]

PARTS["terminal"].append(("BR202.projector","check_hopf369_br202_physical_projector.py",()))

PARTS["terminal"].append(("BR203.moving_projector","check_hopf369_br203_moving_physical_projector.py",()))

PARTS["terminal"].append(("BR204.boost_null","check_hopf369_br204_boost_null.py",()))

PARTS["terminal"].append(("BR205.wall_lorentz","check_hopf369_br205_wall_lorentz.py",()))

PARTS["terminal"].append(("BR207.moving_normal","check_hopf369_br207_moving_normal.py",()))

PARTS["terminal"].append(("BR208.joint_flux","check_hopf369_br208_joint_flux.py",()))

PARTS["terminal"].append(("BR209.bianchi_energy","check_hopf369_br209_bianchi_energy.py",()))

PARTS["terminal"].append(("BR210.collar_trace","check_hopf369_br210_collar_trace.py",()))

PARTS["terminal"].append(("BR211.static_evanescent","check_hopf369_br211_static_evanescent.py",()))

PARTS["terminal"].append(("BR212.glancing_pencil","check_hopf369_br212_glancing_pencil.py",()))

PARTS["terminal"].append(("BR213.glancing_filtration","check_hopf369_br213_glancing_filtration.py",()))

PARTS["terminal"].append(("BR214.frequency_compactification","check_hopf369_br214_frequency_compactification.py",()))

PARTS["terminal"].append(("BR215.damped_scale","check_hopf369_br215_damped_scale.py",()))

PARTS["terminal"].append(("BR216.selective_wall_weight","check_hopf369_br216_selective_wall_weight.py",()))

PARTS["terminal"].append(("BR217.regularized_inverse","check_hopf369_br217_regularized_inverse.py",()))

PARTS["terminal"].append(("BR218.forced_boundary_lift","check_hopf369_br218_forced_boundary_lift.py",()))

PARTS["terminal"].append(("BR219.exterior_source_inverse","check_hopf369_br219_exterior_source_inverse.py",()))

PARTS["terminal"].append(("BR220.normal_constraint_propagation","check_hopf369_br220_normal_constraint_propagation.py",()))

PARTS["terminal"].append(("BR221.finite_physical_transmission","check_hopf369_br221_finite_physical_transmission.py",()))

PARTS["terminal"].append(("BR222.intrinsic_particular","check_hopf369_br222_intrinsic_particular.py",()))

PARTS["terminal"].append(("BR223.regular_complement","check_hopf369_br223_regular_complement.py",()))

PARTS["terminal"].append(("BR224.composed_energy","check_hopf369_br224_composed_energy.py",()))

PARTS["terminal"] += [(f"BR225229.{p}","check_hopf369_br225_229_endpoint_welds.py",("--part",p)) for p in ("periodic","g3","g4","material","atomic")]

PARTS["terminal"] += [(f"BR230233.{p}","check_hopf369_br230_233_dynamic_cut.py",("--part",p)) for p in ("periodic","g4","material")]

PARTS["terminal"] += [(f"BR237239.{p}","check_hopf369_br237_239_geometry.py",("--part",p)) for p in ("wall","material","scaling")]

PARTS["terminal"] += [(f"BR240241.n{n}","check_hopf369_br241_metric_consumer.py",("--n",str(n))) for n in (11,17)]
PARTS["terminal"] += [(f"BR242244.{p}","check_hopf369_br242_244_constraint_history.py",("--part",p)) for p in ("jets","grids")]

PARTS["terminal"] += [(f"BR245247.{p}","check_hopf369_br245_247_subsidiary.py",("--part",p)) for p in ("initial","refine")]

PARTS["terminal"].append(("BR248.energy","check_hopf369_br248_250_forced_subsidiary.py",("--part","energy")))
PARTS["terminal"] += [(f"BR249250.n{n}","check_hopf369_br248_250_forced_subsidiary.py",("--part","refine","--n",str(n))) for n in (11,17,23)]

PARTS["terminal"] += [(f"BR251252.n{n}","check_hopf369_br251_history_jets.py",("--n",str(n))) for n in (11,17,23)]

PARTS["terminal"] += [(f"BR253255.{m}.{k}","check_hopf369_br253_255_time_refinement.py",("--method",m,"--steps",str(k))) for m in ("midpoint","rk4") for k in (8,16,32)]

PARTS["terminal"] += [("BR266.sbp","check_hopf369_br266_sbp.py",()),("BR267.incoming","check_hopf369_br267_incoming.py",())]

PARTS["terminal"] += [(f"BR268272.{p}","check_hopf369_br268_273_endpoint.py",("--part",p)) for p in ("atomic","g4","material","history","analytic")]

PARTS["terminal"] += [("BR273274.reciprocal","check_hopf369_br273_276_reciprocal.py",()),("BR275.atomic","check_hopf369_br275_atomic_marked.py",())]

PARTS["terminal"] += [(f"BR277278.{p}","check_hopf369_br277_278_actual_reciprocal.py",("--part",p)) for p in ("material","cube")]

PARTS["terminal"] += [("BR279.nodal","check_hopf369_br279_nodal_adjoint.py",())]

PARTS["terminal"] += [("BR280.york32","check_hopf369_br280_g4_york.py",()),("BR280.york64","check_hopf369_br280_g4_york.py",("--R","64","--nr","2001","--lmax","6")),("BR281.analytic","check_hopf369_br281_uniform_analytic.py",()),("BR282.corner","check_hopf369_br282_corner_hierarchy.py",())]

PARTS["terminal"] += [("BR283284.g4","check_hopf369_br283_284_g4_coupled.py",()),("BR283284.g4fine","check_hopf369_br283_284_g4_coupled.py",("--n","9","--steps","4","--dt",".001")),("BR285.work","check_hopf369_br285_work.py",())]

PARTS["terminal"] += [("BR287289.audit7","check_hopf369_br287_289_g4_audit.py",()),("BR287289.audit9","check_hopf369_br287_289_g4_audit.py",("--n","9","--steps","4","--dt",".001")),("BR290.curl","check_hopf369_br290_magnetic_curl.py",()),("BR291.reverse7","check_hopf369_br291_reverse_constraints.py",()),("BR291.reverse9","check_hopf369_br291_reverse_constraints.py",("--n","9","--steps","4","--dt",".001"))]

PARTS["terminal"] += [("BR292.geometry7","check_hopf369_br292_geometry_inverse.py",()),("BR292.geometry9","check_hopf369_br292_geometry_inverse.py",("--n","9","--steps","4","--dt",".001"))]

PARTS["terminal"] += [("BR293.cmc7","check_hopf369_br293_cmc_york.py",()),("BR293.cmc9","check_hopf369_br293_cmc_york.py",("--n","9"))]

PARTS["terminal"] += [("BR294.parity7","check_hopf369_br294_parity.py",()),("BR294.parity9","check_hopf369_br294_parity.py",("--n","9"))]

PARTS["terminal"] += [(f"BR295.cmc{n}","check_hopf369_br295_cmc_lift.py",("--n",str(n))+(("--lift",) if n%2 else ())) for n in (6,7,8,9)]

PARTS["terminal"] += [(f"BR296.history{n}","check_hopf369_br296_cmc_history.py",("--n",str(n))) for n in (6,7,8,9)]

PARTS["terminal"] += [(f"BR297299.regions{n}","check_hopf369_br297_299_history_regions.py",("--n",str(n))) for n in (6,7,8,9)] + [("BR297299.time9fine","check_hopf369_br297_299_history_regions.py",("--n","9","--steps","8","--dt",".0005"))]

PARTS["terminal"] += [("BR300.atomic","check_hopf369_br300_literal_atomic.py",()),("BR301.snapshot","check_hopf369_br301_snapshot.py",()),("BR302.boundary7","check_hopf369_br302_boundary.py",("--n","7")),("BR302.boundary9","check_hopf369_br302_boundary.py",("--n","9")),("BR303.wall","check_hopf369_br303_304_source_walls.py",("--part","periodic")),("BR304.caloric","check_hopf369_br303_304_source_walls.py",("--part","material")),("BR305.subsidiary","check_hopf369_br305_sourced_subsidiary.py",())]

PARTS["terminal"] += [
  ("BR307.wall7","check_hopf369_br307_wall_jet_transport.py",()),
  ("BR308.heat","check_hopf369_br308_material_stress_exchange.py",()),
  ("BR309.all-lanes","check_hopf369_br309_terminal_dag.py",()),
  ("BR310.sbp7","check_hopf369_br310_sbp_source_boundary.py",("--n","7")),
  ("BR310.sbp9","check_hopf369_br310_sbp_source_boundary.py",("--n","9")),
]

PARTS["terminal"] += [("BR311.maxwell7","check_hopf369_br311_maxwell_sbp_sat.py",("--n","7")),("BR311.maxwell9","check_hopf369_br311_maxwell_sbp_sat.py",("--n","9"))]

PARTS["terminal"] += [
 ("BR312.manufactured7","check_hopf369_br312_conformal_adm_sbp.py",("--n","7")),
 ("BR312.manufactured9","check_hopf369_br312_conformal_adm_sbp.py",("--n","9")),
 ("BR312.original7","check_hopf369_br312_conformal_adm_sbp.py",("--n","7","--mode","original")),
 ("BR312.original9","check_hopf369_br312_conformal_adm_sbp.py",("--n","9","--mode","original")),
 ("BR313.manufactured7","check_hopf369_br313_midpoint_conformal_sbp.py",("--n","7")),
 ("BR313.manufactured9","check_hopf369_br313_midpoint_conformal_sbp.py",("--n","9")),
 ("BR313.original7","check_hopf369_br313_midpoint_conformal_sbp.py",("--n","7","--mode","original")),
 ("BR313.original9","check_hopf369_br313_midpoint_conformal_sbp.py",("--n","9","--mode","original")),
 ("BR314.manufactured7","check_hopf369_br314_reflecting_divcurl.py",("--n","7")),
 ("BR314.manufactured9","check_hopf369_br314_reflecting_divcurl.py",("--n","9")),
 ("BR314.original7","check_hopf369_br314_reflecting_divcurl.py",("--n","7","--mode","original")),
 ("BR314.original9","check_hopf369_br314_reflecting_divcurl.py",("--n","9","--mode","original"))
]

PARTS["terminal"] += [
 ("BR315.manufactured7","check_hopf369_br315_spd_adm_characteristic.py",("--n","7")),
 ("BR315.manufactured9","check_hopf369_br315_spd_adm_characteristic.py",("--n","9")),
 ("BR315.original7","check_hopf369_br315_spd_adm_characteristic.py",("--n","7","--mode","original")),
 ("BR315.original9","check_hopf369_br315_spd_adm_characteristic.py",("--n","9","--mode","original"))
]

PARTS["terminal"] += [
 ("BR316.manufactured5","check_hopf369_br316_divfree_energy_projection.py",("--n","5")),
 ("BR316.manufactured7","check_hopf369_br316_divfree_energy_projection.py",("--n","7")),
 ("BR316.manufactured9","check_hopf369_br316_divfree_energy_projection.py",("--n","9")),
 ("BR316.original5","check_hopf369_br316_divfree_energy_projection.py",("--n","5","--mode","original")),
 ("BR316.original7","check_hopf369_br316_divfree_energy_projection.py",("--n","7","--mode","original")),
 ("BR316.original9","check_hopf369_br316_divfree_energy_projection.py",("--n","9","--mode","original")),
 ("BR317.exact","check_hopf369_br317_exact_projection_lemma.py",())
]

PARTS["terminal"] += [
 ("BR318.local5","check_hopf369_br318_local_curl_boundary.py",("--n","5")),
 ("BR318.local7","check_hopf369_br318_local_curl_boundary.py",("--n","7")),
 ("BR318.local9","check_hopf369_br318_local_curl_boundary.py",("--n","9")),
 ("BR318.original7","check_hopf369_br318_local_curl_boundary.py",("--n","7","--mode","original")),
 ("BR318.original9","check_hopf369_br318_local_curl_boundary.py",("--n","9","--mode","original")),
 ("BR319.harmonic3","check_hopf369_br319_harmonic_cokernel.py",("--n","3")),
 ("BR319.harmonic4","check_hopf369_br319_harmonic_cokernel.py",("--n","4")),
 ("BR319.harmonic5","check_hopf369_br319_harmonic_cokernel.py",("--n","5")),
 ("BR320.ports3","check_hopf369_br320_curl_harmonic_split.py",("--n","3")),
 ("BR320.ports4","check_hopf369_br320_curl_harmonic_split.py",("--n","4")),
 ("BR320.ports5","check_hopf369_br320_curl_harmonic_split.py",("--n","5"))
]

PARTS["terminal"] += [
 ("BR321.ports3","check_hopf369_br321_harmonic_energy_ports.py",("--n","3")),
 ("BR321.ports5","check_hopf369_br321_harmonic_energy_ports.py",("--n","5")),
 ("BR321.ports7","check_hopf369_br321_harmonic_energy_ports.py",("--n","7")),
 ("BR321.ports9","check_hopf369_br321_harmonic_energy_ports.py",("--n","9")),
 ("BR321.refine7","check_hopf369_br321_harmonic_energy_ports.py",("--n","7","--steps","12","--dt",".0005")),
 ("BR321.original7","check_hopf369_br321_harmonic_energy_ports.py",("--n","7","--mode","original")),
 ("BR321.original9","check_hopf369_br321_harmonic_energy_ports.py",("--n","9","--mode","original")),
 ("BR322.exact","check_hopf369_br322_exact_port_lemma.py",())
]

PARTS["terminal"] += [
 ("BR323.driven3","check_hopf369_br323_driven_reservoir.py",("--n","3")),
 ("BR323.driven5","check_hopf369_br323_driven_reservoir.py",("--n","5")),
 ("BR323.driven7","check_hopf369_br323_driven_reservoir.py",("--n","7")),
 ("BR323.driven9","check_hopf369_br323_driven_reservoir.py",("--n","9")),
 ("BR323.zero7","check_hopf369_br323_driven_reservoir.py",("--n","7","--drive","zero")),
 ("BR323.refine7","check_hopf369_br323_driven_reservoir.py",("--n","7","--steps","12","--dt",".0005")),
 ("BR323.original7","check_hopf369_br323_driven_reservoir.py",("--n","7","--mode","original")),
 ("BR323.original9","check_hopf369_br323_driven_reservoir.py",("--n","9","--mode","original")),
 ("BR324.exact","check_hopf369_br324_reservoir_certificate.py",())
]

PARTS["terminal"] += [
 ("BR325.ADMstress","check_hopf369_br325_adm_port_stress.py",()),
 ("BR326.portDemand","check_hopf369_br326_source_admission.py",()),
 ("BR327.stressInverse","check_hopf369_br327_stress_inverse.py",())
]

PARTS["terminal"] += (("BR328.moving","check_hopf369_br328_moving_worldtube_exact.py",()),("BR329.manufactured4","check_hopf369_br329_full_face_packet.py",("--n","4")),("BR329.manufactured5","check_hopf369_br329_full_face_packet.py",("--n","5")),("BR329.manufactured7","check_hopf369_br329_full_face_packet.py",("--n","7")),("BR329.manufactured9","check_hopf369_br329_full_face_packet.py",("--n","9")),("BR329.original7","check_hopf369_br329_full_face_packet.py",("--n","7","--mode","original")),("BR329.original9","check_hopf369_br329_full_face_packet.py",("--n","9","--mode","original")),("BR330.parity3","check_hopf369_br330_parity_trace.py",("--n","3")),("BR330.parity4","check_hopf369_br330_parity_trace.py",("--n","4")),("BR330.parity5","check_hopf369_br330_parity_trace.py",("--n","5")),("BR330.parity6","check_hopf369_br330_parity_trace.py",("--n","6")),("BR330.parity7","check_hopf369_br330_parity_trace.py",("--n","7")),("BR330.parity8","check_hopf369_br330_parity_trace.py",("--n","8")),("BR330.parity9","check_hopf369_br330_parity_trace.py",("--n","9")),("BR331.dual4","check_hopf369_br331_full_trace_bidirectional.py",("--n","4")),("BR331.dual5","check_hopf369_br331_full_trace_bidirectional.py",("--n","5")),("BR331.dual7","check_hopf369_br331_full_trace_bidirectional.py",("--n","7")),("BR331.dual8","check_hopf369_br331_full_trace_bidirectional.py",("--n","8")),("BR331.dual9","check_hopf369_br331_full_trace_bidirectional.py",("--n","9")),("BR332.all-grid","check_hopf369_br332_universal_parity_proof.py",()))

PARTS["terminal"] += [
    ("BR333.continuum","check_hopf369_br333_335_source_hodge.py",("--part","continuum")),
    *[(f"BR334.finite{n}","check_hopf369_br333_335_source_hodge.py",("--part","finite","--n",str(n))) for n in (4,5,8,9)],
    *[(f"BR335.original{n}","check_hopf369_br333_335_source_hodge.py",("--part","original","--n",str(n))) for n in (7,9)],
    *[(f"BR335.history{n}","check_hopf369_br333_335_source_hodge.py",("--part","original","--n",str(n),"--steps","2")) for n in (7,9)],
]

PARTS["terminal"] += [
    ("BR336.action","check_hopf369_br336_339_action_boundary.py",("--part","action")),
    ("BR339.ward","check_hopf369_br336_339_action_boundary.py",("--part","ward")),
    *[(f"BR337338.original{n}","check_hopf369_br336_339_action_boundary.py",("--part","source","--n",str(n))) for n in (7,9)],
    *[(f"BR337338.history{n}","check_hopf369_br336_339_action_boundary.py",("--part","source","--n",str(n),"--steps","2")) for n in (7,9)],
]

PARTS["terminal"] += [
    ("BR340.exact","check_hopf369_br340_343_stiff_pencil.py",("--part","exact")),
    ("BR341.controls","check_hopf369_br340_343_stiff_pencil.py",("--part","controls")),
    *[(f"BR342.original{n}","check_hopf369_br340_343_stiff_pencil.py",("--part","original","--n",str(n))) for n in (7,9)],
]

PARTS["terminal"] += [
    ("BR344.initial","check_hopf369_br344_347_continuum_trace.py",("--part","initial")),
    ("BR345.controls","check_hopf369_br344_347_continuum_trace.py",("--part","controls")),
    ("BR346.gauss","check_hopf369_br344_347_continuum_trace.py",("--part","gauss")),
    *[(f"BR347.source{n}","check_hopf369_br344_347_continuum_trace.py",("--part","source","--n",str(n))) for n in (7,9)],
]

PARTS["terminal"] += [(f"BR348351.{p}","check_hopf369_br348_351_refinement.py",("--part",p)) for p in ("space","time","collar","elliptic","energy")]

PARTS["terminal"] += [
    ("BR352355.constant","check_hopf369_br352_355_symmetric_sbp.py",("--part","constant")),
    ("BR355.convergence","check_hopf369_br352_355_symmetric_sbp.py",("--part","convergence")),
    *[(f"BR352354.original{n}","check_hopf369_br352_355_symmetric_sbp.py",("--part","original","--n",str(n))) for n in (5,7)],
]

PARTS["terminal"] += [
    *[(f"BR356357.source{n}","check_hopf369_br356_359_coordinate_tangent.py",("--part","source","--n",str(n))) for n in (5,7)],
    ("BR358.metric","check_hopf369_br356_359_coordinate_tangent.py",("--part","metric")),
    ("BR359.wave","check_hopf369_br356_359_coordinate_tangent.py",("--part","wave")),
]

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def manifest_hash():
    # Include all directly used original operators and test sources; changes
    # anywhere relevant invalidate cached PASS. This is intentionally
    # conservative: new source commits force independent replay.
    # Include all original spatial constraint producers (BL/BM/BN/AK),
    # as well as BR/BS consumers and pinned source receipts. Without
    # these a cached PASS could survive a change to the source operator.
    paths=sorted(SCRIPTS.glob("check_hopf369_*.py"))
    paths+=sorted(SCRIPTS.glob("hopf369_*.py"))
    paths+=sorted((ROOT/"DASHI/Physics/Foundations").glob("Hopf369*.agda"))
    path_artifacts=ROOT/"Artifacts/hopf369"
    if path_artifacts.is_dir():
        paths+=sorted(p for p in path_artifacts.rglob("*") if p.is_file())
    paths.append(Path(__file__).resolve())
    h=hashlib.sha256()
    for p in paths:
        if not p.is_file(): continue
        h.update(str(p.relative_to(ROOT)).encode());h.update(p.read_bytes())
    h.update(sys.version.encode())
    return h.hexdigest()

def atomic_json(path,obj):
    tmp=path.with_suffix(".tmp")
    with tmp.open("w") as out:
        json.dump(obj,out,indent=2,sort_keys=True)
        out.flush();os.fsync(out.fileno())
    os.replace(tmp,path)

def stage(label,script,args,receipts,identity,seconds):
    path=receipts/(label.replace("/","_")+".json")
    cmd=[sys.executable,str(SCRIPTS/script),*args]
    runid=hashlib.sha256(json.dumps([identity,cmd],sort_keys=True).encode()).hexdigest()
    if path.exists():
        previous=json.loads(path.read_text())
        if previous.get("runid")==runid and previous.get("status")=="PASS":
            return "CACHED_PASS"
    environment=dict(os.environ)
    environment.update(OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",
                       OMP_NUM_THREADS="1",NUMEXPR_NUM_THREADS="1")
    begin=time.monotonic()
    try:
        result=subprocess.run(cmd,cwd=SCRIPTS,env=environment,text=True,
                   stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=seconds)
        status="PASS" if result.returncode==0 else "FAIL"
        output=result.stdout[-14000:];error=result.stderr[-14000:]
        code=result.returncode
    except subprocess.TimeoutExpired as exc:
        status="TIMEOUT"
        output=(exc.stdout or b"")
        error=(exc.stderr or b"")
        if isinstance(output,bytes):output=output.decode("utf-8","replace")
        if isinstance(error,bytes):error=error.decode("utf-8","replace")
        output=output[-14000:];error=error[-14000:]
        code=None
    receipt=dict(name=label,status=status,runid=runid,source_identity=identity,
         command=cmd,returncode=code,elapsed_seconds=round(time.monotonic()-begin,3),
         stdout=output,stderr=error,acceptance="source checker only; Agda kernel unrun")
    atomic_json(path,receipt)
    return status

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--part",choices=("fast","heavy","frontier","closure","terminal","all"),default="frontier")
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--seconds",type=int,default=90)
    args=parser.parse_args()
    if not 1<=args.seconds<=90:raise ValueError("bounded run: max 90 seconds/case")
    args.output.mkdir(parents=True,exist_ok=True)
    ident=manifest_hash()
    if args.part=="all":
        plans=PARTS["fast"]+PARTS["heavy"]+PARTS["terminal"]
    elif args.part=="closure":
        plans=[p for group in ("fast","heavy") for p in PARTS[group]
               if p[0].split(".")[0] in {"BR79","BR80","BR81","BR82","BR83","BR84","BR85","BR86","BR87","BR88","BR89","BR90","BR91","BR92","BR93","BR94","BR95","BR96","BR97","BR98","BR99","BR100","BR101","BR102","BR103","BR104","BR105","BR106","BR107","BR108","BR109","BR110","BR111","BR112","BR113","BR114","BR115","BR116","BR117","BR118","BR119","BR120","BR121","BR122","BR123","BR124","BR125","BR126","BR127","BR128","BR129","BR130","BR131","BR132","BR133","BR134","BR135","BR136","BR137","BR138","BR139","BR140","BR141","BR142","BR143","BR144","BR145","BR146","BR147","BR148","BR149","BR150","BR151","BR152","BR153","BR154","BR155","BR156","BR157","BR158","BR159","BR160","BR161","BR162","BR163","BR164","BR165","BR166","BR167","BR168","BR169","BR170","BR171","BR172","BR173","BR174","BR175","BR176","BR177"}]
    elif args.part=="frontier":
        plans=[p for group in ("fast","heavy") for p in PARTS[group]
               if p[0].split(".")[0] in {"BR52","BR53","BR54","BR55","BR56","BR57","BR58","BR59","BR60","BR61","BR62","BR63","BR64","BR65","BR66","BR67","BR68","BR69","BR70","BR71","BR72","BR73","BR74","BR75","BR76","BR77","BR78","BR79","BR80","BR81","BR82","BR83","BR84","BR85","BR86","BR87","BR88","BR89","BR90","BR91","BR92","BR93","BR94","BR95","BR96","BR97","BR98","BR99","BR100","BR101","BR102","BR103","BR104","BR105","BR106","BR107","BR108","BR109","BR110","BR111","BR112","BR113","BR114","BR115","BR116","BR117","BR118","BR119","BR120","BR121","BR122","BR123","BR124","BR125","BR126","BR127","BR128","BR129","BR130","BR131","BR132","BR133","BR134","BR135","BR136","BR137","BR138","BR139","BR140","BR141","BR142","BR143","BR144","BR145","BR146","BR147","BR148","BR149","BR150","BR151","BR152","BR153","BR154","BR155","BR156","BR157","BR158","BR159","BR160","BR161","BR162","BR163","BR164","BR165","BR166","BR167","BR168","BR169","BR170","BR171","BR172","BR173","BR174","BR175","BR176","BR177"}]
    else:
        plans=PARTS[args.part]
    if args.part in ("closure","frontier"): plans += PARTS["terminal"]
    outcome={}
    campaign_start=time.monotonic()
    for index,(label,script,opts) in enumerate(plans,1):
        outcome[label]=stage(label,script,opts,args.output,ident,args.seconds)
        elapsed=max(time.monotonic()-campaign_start,1e-9)
        rate=index/elapsed
        print(label,outcome[label],f"{index}/{len(plans)} rate={rate:.3f} stages/s ETA={(len(plans)-index)/rate:.1f}s",flush=True)
    atomic_json(args.output/"summary.json",dict(source_identity=ident,part=args.part,
          outcomes=outcome,all_accepted=all(v in ("PASS","CACHED_PASS") for v in outcome.values()),
          native_kernel_accepted=False,physical_pde_theorem_accepted=False))
    if any(v not in ("PASS","CACHED_PASS") for v in outcome.values()):sys.exit(1)

if __name__=="__main__":main()
