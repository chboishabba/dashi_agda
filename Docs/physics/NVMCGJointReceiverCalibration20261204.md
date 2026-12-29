# NV-MCG joint receiver: laboratory calibration and phantom acceptance

Scope: consenting clinical measurements as reported by their authors, and controlled calibrated magnetic phantoms. No remote biometric detection or attribution claim. This is a source implementation and calibration contract, not an achieved instrument.

## Prior owners

- Original MCG PR #1238 and PR #1530, particularly DiamondMCGFiniteCovarianceCarrierWeldExact and DiamondMCGArrayResidualNoiseMaxCut20261118.md.
- PR #1573: NVGoldenQuadraticActionExact, NVCayleyFullHamiltonianStepExact, NVCollectiveThermalComplianceExact.
- Original axial branch and optical readout owners remain distinct. No reuse of a nominal noise figure as a measured cross-spectrum.

## New native implementation

NVJointAxialTensorReadoutExact reads the original labelled axial transitions after an explicitly shared axial shift. The half-difference returns gamma B and the half-sum returns D plus the shift. Both channels reconstruct both original branch values. It consumes the original tensor observation for the four native diamond axes. This does not prove that a full transverse Hamiltonian yields this ideal pair law. The experimental transfer from microwave/optical data to branch estimates must be calibrated.

For covariance [[a,c],[c,b]] of the two branch estimates, the odd/even transform gives variances (a+b-2c)/4 and (a+b+2c)/4 and cross covariance (a-b)/4. A common-mode perturbation cancels, while an antisymmetric perturbation survives. These are exact algebraic controls and not a measured receiver noise gain. Original finite rational matrix and original MCG response producers are imported.

## Public experimental source

Omar et al., Science Advances 12 (2026), eaeg5281, DOI 10.1126/sciadv.aeg5281, article date 2026-09-16, issue 2026-09-18. https://pmc.ncbi.nlm.nih.gov/articles/PMC13580569/
Figure 1 reports JGU 13 pT/sqrt(Hz), 12000 averages, shielded; ZAQuant 7 pT/sqrt(Hz), 300 averages, partially shielded; Q.ANT 26 pT/sqrt(Hz), 2000 averages, filtered acquisition. These are figure-specific reported baselines, not uniform cardiac-band PSD. Q.ANT processing used notch filtering and high-pass above 8 Hz. The diamond measurements needed averaging; the separate OPM array is not a diamond array.

Dataset: https://doi.org/10.6084/m9.figshare.32677068.v1 ; NLM catalogue https://datasetcatalog.nlm.nih.gov/dataset?q=0003075106 (CC BY 4.0). Checked 2026-12-04: Figshare landing and API inaccessible from the available web session; file inventory, hashes, raw timestamps, branch data and noise records NOT acquired. No fabricated data or empirical replay.

## Remaining implementation contract

1. Bind measured branch fits (including line assignment, bandwidth, units and uncertainties) to the original NV optical/pulse response. For full transverse mixing use measured Jacobians or the same actual Hamiltonian, not the ideal shared-shift identity by itself.
2. Derive actual joint magnetic and tensor transfer, including the two missing diagonal tensor directions only when independent orientations/readouts exist. Keep fixed aggregate optical/measurement resources.
3. Reuse original covariance normal-equation and residual-loss owners for laboratory phantom measurements. Include negative controls for nuisance collinear with signal. Do not infer improvement from a frame eigenvalue alone.
4. Replay published near-body data only when actual files and conventions are available; distinguish averaged trace, noise spectra and raw simultaneous measurements.
5. Compare calibrated receiver models on a controlled source with known field and noise; no extrapolated remote person-sensing claim.

No Agda kernel run or CI; source authored, native acceptance pending.

## Transverse strain negative control

NVExcitedDoubletInvariantExact consumes the existing complex Hamiltonian entries, restricting u=v=0 (no coupling to m_s=0). The excited-doublet trace is 2D, determinant D²-(gamma B)²-e²-f², and discriminant 4[(gamma B)²+e²+f²]. Pure axial magnetic splitting and pure transverse strain of the same magnitude have identical characteristic polynomials, though eigenvectors and optical response can differ. The ideal odd/even branch law therefore cannot be applied to arbitrary mixed eigenlines. This is a native algebraic negative control, not a calibrated device result.


## Whole-source optical generator reuse (2026-12-04)
Master already owns NVFiveLevelOpticalMasterExact and NVOpticalRateSteadyStateExact; the former is the selected population generator. The new source builds homogeneous stationary weights for its eight rates, all five stationarity equations, conditional normalized steady state, finite Euler history and mass preservation, and the explicit dephased ground preparation from the original Cayley state. No new phenomenological generator. Coherent spin/optical dissipation transport and calibrated rates are still independent. Experimental prior art: https://doi.org/10.1038/s41535-026-00869-5 (ensemble dephasing, multiple material contributions, five-level CW model); https://doi.org/10.1103/28t7-7gcn (absolute vector accuracy via NV Hamiltonian); https://doi.org/10.1126/sciadv.aeg5281 (averaged clinical MCG). These do not provide the missing device-specific joint covariance. No new raw dataset acquired.

The total rational Cayley source now has a native-written positivity and reciprocal construction using the original Balaban arithmetic owners. It composes the original Hamiltonian step, dephased preparation, five-level population history and original photon collection without a supplied reciprocal. Physical calibration and simultaneous coherent optical dynamics are still open.
