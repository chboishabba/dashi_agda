# Atom369-Hopf differential experiment
## Pre-registration and telemetry specification

Version: 2026-12-27
Status: preregistration schema only; no empirical result is claimed.

## Objective

Test whether a 369-locked carrier produces a differential phase or impulse
when ordinary Maxwell fields are null in the interaction region.

The primary contrast is a locked 369/Hopf arm against a matched unlocked or
symmetry-reversed control arm. The experiment must be blinded before the
Hopf-on/Hopf-off labels are revealed.

## Required null conditions

The recorded test region must establish:

1. F_EM(mu,nu) = 0 within the declared uncertainty;
2. matched gravitational potential and worldline;
3. partial_mu Phi = 0 over the comparison volume;
4. ordinary Stark, Zeeman, collisional, refractive, thermal, servo, and
   mechanical channels measured as controls.

A static pure-gauge connection is not sufficient for an impulse. The
non-Maxwell alternative requires non-trivial phase holonomy or a non-zero
projected R_phase(mu,nu)u^nu.

## Registered parameters

The machine-readable parameter file must provide:

kappa, Phi_m, omega0_hz, rphase_rate_hz, rphase_accel_m_s2,
interrogation_time_s, drive_frequency_hz, spectral_gap_hz,
drive_matrix_element, carrier_mass_kg, geometry_gain, temperature_K,
decoherence_rate_hz, and lock_bandwidth_hz.

The scalar rphase values are calibrated projections of the tensor R_phase,
not substitutions for the tensor itself.

## Primary observables

y_phi = (phi_lock - phi_control)/(2 pi T)
and Delta_nu/nu = y_phi.

For the universal lane:
Delta_a^mu = c Phi R_phase^mu_nu u^nu
when F_EM = 0 and partial_mu Phi = 0.

Telemetry must also report:
Delta_P_receiver + Delta_P_connection + Delta_P_Phi + Delta_P_boundary = 0
within the registered uncertainty.

## Platform comparison

The three candidate platform labels are trapped-ion-qutrit,
superconducting-ring, and helical-rf-plasma-cavity. No platform is
declared feasible until its configuration clears the supplied adiabatic,
locking, clock-noise, acceleration-noise, and momentum-flux criteria.

## Blinding and controls

Each run includes randomized pre-registered labels for Hopf-on, Hopf-off,
Maxwell-null control, ordinary-field positive control, symmetry-reversed
control, and sham. Analysis code is frozen before unblinding. The raw
data digest and analysis-code hash belong in the signed receipt.

## Promotion rule

No value of kappa or R_phase is promoted unless the null-Maxwell condition
is independently verified, the locked/control differential survives the
nuisance model, receiver and field/boundary momentum balance closes,
uncertainty is below the claimed effect, raw telemetry is hashed, and an
independent reproduction is signed.


## SI-derived calibration defaults

The repo supplies exact anchors (c=299792458 {m m,s^{-1}}),
(
u_{Cs}=9192631770 {m Hz}), and
(h=6.62607015\times10^{-34} {m J,s}).

Using (omega_0=2\pi
u_{Cs}), the registered model calibration is:

- (omega_0=57759008871.57627 {m rad,s^{-1}});
- (Phi=0.0051904017028161055 {m m});
- (c/
u_{Cs}=0.03261225571749406 {m m});
- (m_{eff}=6.777265312312068\times10^{-41} {m kg}) for (p_\theta=\hbar).

These values are derived calibration values, not measured atomic-structure
claims. The sweep fills them automatically; only model-specific coupling,
phase-curl, gap, drive, decoherence, and noise values remain to be supplied.
