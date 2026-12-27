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
