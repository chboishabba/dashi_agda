# Trialectic / golden / NV selection — 2026-12-04

## Ownership and acceptance

Cross-programme branch, not a replacement for the original reasoning, diamond, Moonshine, string or YM owners. Classical prior art: finite projective geometry, spherical designs and tight frames, icosahedral equiangular lines, Fibonacci/Cassini, Griess (1990), Wilson lattice gauge theory, Kaluza–Klein and OS reconstruction. DASHI contribution: the specific typed chart, comparisons and source adapters. JMD/Monster source attribution remains with its original owners; coefficient counts do not identify representations.

The six historical reference artifacts are retained byte-for-byte. See scripts/dashi_{five_six,trace_geometry,trialectic_nv_golden}_check.py and Artifacts/trialectic_geometry/. Historical local receipts: 26030, 3875, 736 checks respectively (not new execution on this branch). Their original paths are retained in the reference scripts; two write to /mnt/data, so use a suitable local output directory when replaying. No CI used.

New native source: DASHI/Reasoning/TrialecticKernel5ReflectionCodecExact.agda imports the original Kernel5 and original mod-three operations. Two-way chart and reflection commuting square are source-written; Agda not available here. No claim of kernel acceptance.

New local exact SymPy 1.14 reference: scripts/check_golden_quadratic_selector.py --receipt /tmp/golden_quadratic_selector.json (47 checks). Initial structural symbolic equality assertion repaired to compare the simplified difference. The mathematical result was unchanged.

## Exact quadratic observer selector

For positive t use the six lines (1,t,0),(-1,t,0),(0,1,t),(0,-1,t),(t,0,1),(t,0,-1), normalizing each to unit n_i. At t=1 these are the original face-diagonal strata of the punctured 27 carrier. On Sym_0^2(R^3) use Q_i=n_i n_i^T-I/3 and frame operator F=sum_i Q_i tensor Q_i. With Frobenius-orthonormal diagonal and off-diagonal bases, F has eigenvalues d twice and o three times, where

    d=2(1+t^4-t^2)/(1+t^2)^2
    o=4t^2/(1+t^2)^2
    2d+3o=4.

For any six unit directions trace F=6*(2/3)=4, so lambda_min(F)<=4/5, equality iff F=(4/5)I. In the selected family d=o iff t^4-3t^2+1=0 iff t=phi or 1/phi (positive). Both attain the global six-line upper bound. Native t=1 has eigenvalues (1/2,1/2,1,1,1); golden minimum increases from 1/2 to 4/5 (60%) and condition number improves from 2 to 1. At optimum squared line inner products are 1/5 and Q Gram is (4/5)I_6-(2/15)11^T. Thus six observations contain five independent traceless quadratic modes, exactly one linear dependency, and Q=(5/4)sum_i q_i Q_i. Full symmetric tensors can additionally recover the scalar trace from the mean.

Original coordinate-axis frame F_A=diag(1,1,0,0,0), four NV body-diagonal frame F_N=diag(0,0,8/9,8/9,8/9). Hence F_A+(9/8)F_N=I, and all thirteen original directions weighted by axial 1, face 1, body 9/16 give (3/2)I. These weights are mathematical observation weights, not measured device weights.

This selects golden geometry for an E-optimal equal-noise quadratic observation problem, not a physical energy minimum. The original signed FRACTRAN golden macro has the same quadratic root, but a path-to-deformation transport is not yet supplied.

## Priority ledger

- P0 native Kernel5 reflection chart: source written; kernel check on local golden worktree required. Then cyclic AB/BC/CA rechart, triangle coherence and actual synthesis paths; do not assume transposition is logical negation.
- P0 golden observer: exact finite reference PASS; general Agda real/rational quadratic frame proof and source action transport still open. Use original IcosahedralSO3RestrictionJ0To35Exact and DiamondTernary111AxisBridgeExact, not duplicate irreps.
- P0 HEPData: original mask P=diag(1,0,1,0,1); 153/156 exact residual descents, 156/156 within 1e-12, 123/156 full norm descents on stored decimal trajectories. Derive actual fitted-coordinate map from original source; dimensional isomorphism is insufficient.
- P0 same-source selection: actual NV spin/strain/optical Hamiltonian and noise model; cubic-vs-icosahedral energy, path weights and geometry; distinguish observer optimum from energy optimum.
- P0 YM/KK/string: use original continuous SU3 Haar pushforward (P0.38), same-source OS and causal metric; classical marginality plus one timelike component selects (3,1) conditionally, does not prove universal UV selection. Integrate higher-dimensional fibre rather than deleting it.
- P1 243 minus constant diagonal: original Griess M81 chart, 24 symmetric +216 residual; recover actual E8 source action, no count-only identification.
- P1 path measure: reversible vs driven fine rates with same coarse generator, preserve path orientation and entropy production. Source weights and physical time required.

Proof leads development; development leads run. No product-runtime implementation or claims of Agda/Lean acceptance, physical calibration, universal TOE completion, or Clay solution.
