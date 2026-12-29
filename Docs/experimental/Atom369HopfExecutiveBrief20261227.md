# Atom369-Hopf differential test
## One-page laboratory brief

### What is being tested?

A same-location locked/control comparison asks whether a 369-phase-locked
carrier produces a residual clock phase or mechanical impulse when ordinary
Maxwell fields are nulled in the interaction region.

The test is not a claim that a vector potential alone produces force. A
static pure gauge must remain null. The alternative channel requires a
measured non-trivial phase holonomy or projected phase curvature
R_phase(mu,nu) u^nu.

### Primary observables

Clock channel:

    y_phi = (phi_locked - phi_control) / (2 pi T)
    Delta_nu / nu = y_phi

Mechanical channel:

    Delta a^mu = c Phi R_phase^mu_nu u^nu

Back-reaction closure:

    Delta P_receiver + Delta P_connection
      + Delta P_Phi + Delta P_boundary = 0

The Cs-133 SI calibration lane supplies:

- c = 299792458 m/s;
- nu_Cs = 9192631770 Hz;
- omega0 = 2 pi nu_Cs;
- Phi = 5.1904017028161055 mm;
- c Phi = approximately 1.556e6 m2/s.

### Candidate platforms

1. Trapped-ion/qutrit clock: highest phase-readout relevance, smallest
   coherent mass.
2. Superconducting ring: strongest phase-coherence candidate, with a
   torsion receiver.
3. Helical RF/plasma cavity: closest geometric analogue to the filament
   picture, but requires the strongest environmental controls.

The current benchmark JSON is a candidate-input file. Its noise values
must be verified against primary instrument records before use as bounds.

### Required controls

- Maxwell-null field mapping inside and outside the test region;
- Hopf-on, Hopf-off, and symmetry-reversed runs;
- polarity reversal and mass-swapped receiver;
- thermal, pressure, vibration, acoustic, servo, and mechanical shams;
- blinded randomized run labels;
- independent replication.

### Promotion criteria

A positive result requires all of the following:

1. differential signal survives nuisance regression and control reversals;
2. ordinary E, B, Stark, Zeeman, collisional, refractive, thermal, and
   ionic-wind channels are excluded;
3. receiver and field/boundary momentum telemetry close;
4. raw data and analysis code are hashed;
5. an independent laboratory reproduces the effect.

### Attribution boundary

The historical lanes are source context, not evidence of the proposed effect:

- Ning Li: existing repo attribution and source-diligence owners;
- Amy Eskridge: existing HAL5 talk/claim-attribution and evidence owners;
- Thomas Townsend Brown: existing patent/source-registry owners;
- Project Winterhaven/electrogravitics: retain the repo's source audit and
  do not treat program references as measurements.

The new contribution is the same-object test protocol, conservation
ledger, parameter seam, and fail-closed promotion receipt. Historical
authors retain attribution; attributed claims are not promoted as facts.


### Dual-species common-mode extension

The preferred first protocol is a co-located Cs reference and a second
clock species (Rb-87 or an optical clock) interrogated in the same cavity
and schedule. The differential observable is

    delta_y = delta_nu_A/nu_A - delta_nu_B/nu_B

with common cavity, timing, vibration, and environmental channels
regressed before testing the residual. A candidate phase-curl contribution
has the species dependence

    R_phase/omega_A - R_phase/omega_B

while ordinary Zeeman, Stark, collisional, and refractive terms are
measured as explicit nuisance regressors. This protocol is encoded in
Atom369HopfDualSpeciesDifferentialExact.agda and remains unpromoted until
the second clock's calibration receipt is attached.

### Source ledger

The benchmark package now attaches primary-paper metadata for NIST-F4
(DOI 10.1088/1681-7575/adc7bd), the 27Al+ quantum-logic clock
(DOI 10.1103/PhysRevLett.123.033201), and a torsional-pendulum
cross-check (DOI 10.1038/s42005-026-02514-w). These verify instrument
performance statements only; they do not verify an Atom369 signal or
authorize a model-specific coupling.


### Reproducible ingestion tools

The repo now includes:

- `atom369_hopf_wannier_certificate.py`, with a periodic-Mathieu
  band-edge lane in addition to the harmonic Gaussian certificate;
- `atom369_hopf_cms_tabletop_fit.py`, which accepts a source-owned CMS
  CSV, Q2 column, measured value, uncertainty, eta, trial R_phase, and an
  explicitly supplied response factor.

The CMS tool does not infer a new response law or treat a null CMS result
as a positive signal. It outputs conditional five-sigma exclusion tables
for the shared parameter seam and feeds the result into the existing
fail-closed experimental workflow.
