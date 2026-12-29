# W96 — original analytic reduced root, joint inverse, forced image

Scope: original frozen F8 collar, t=1, k=32, incoming characteristic outer condition. This is not the variable-time IBVP or physical source admission. W95 source and original owner pins retained.

## Common holomorphic frame

Use the unnormalized W95 normal frame Y, with xi=(d-n)/d and d=1/8. The original frozen coefficient K_j(z) and wall map W(z) are polynomials of degree at most two in z; the incoming frame at the outer face is affine in z and the Dirichlet frame is constant. Reconstruct the polynomial exactly from its values at z0 and z0±1 (interval enclosures, not finite-difference differentiation). For P=partial_z Y, coefficient recurrences are

    (j+1)Y_{j+1}=sum_{i=0}^j K_i Y_{j-i},
    (j+1)P_{j+1}=sum_{i=0}^j (K_i P_{j-i}+K'_i Y_{j-i}).

Embed Y into the 34x19 normal/material amplitude map E; derivative material block is zero. A=W E, A'=W' E+W E'. First 19 rows A_r are the original reduced boundary/material operator; all 24 rows A_j append original harmonic constraints. No QR basis interpolation, projected source or model substitution.

Use the W95 complex norm (absolute real plus absolute imaginary entry, induced maximum row sum), directed norm-ball operations and explicit real multiply/add. Normal Taylor order 144; original scalar lift arithmetic allowance tightened from 2^-40 to 2^-43, still above gamma_548 for binary64 (u=2^-53, 548 operations bound covers 30 complex dot terms, <=144 sums and divisions). Original scalar lift has <=11 accumulated terms. Subnormal allowance retained. Interval endpoints and analytic majorant use mpmath.iv. Floating-point root and SVD are only candidate producers. All certificate conclusions are conditional on these arithmetic primitives, no formally verified interval library claim.

For a z diamond of radius r, the enlarged complex rectangle with extra half-width 1/16 encloses every frequency circle of radius 1/16 centred in that diamond. W95 analytic normal radius 2 yields tail E_N <= 2 exp(2M) ||Y_0|| 2^-N. Cauchy in z gives a safe derivative tail <=32 E_N. Neither tail is a mesh-difference estimate.

## Bordered existence and simplicity

Normalize a nonzero candidate x by fixing one pivot coordinate x_p=1. Let u=(x_free,z) in C^19, F(u)=A_r(z)x. The full Jacobian is J=[A_r[:,free], A'_r x]. For a fixed approximate inverse T, bound on a closed product of complex diamonds of radius r:

    eta >= ||T F(u0)||,
    delta >= sup ||I-T J(u)||,
    delta < 1, eta + delta*r < r.

The map u -> u-TF(u) is a contraction of the closed ball into itself. Since TJ is invertible, T is invertible; the unique fixed point in that ball is a true normalized reduced null vector. J invertible at the root implies the free columns have rank 18 and A'_r x is not in their range: the reduced determinant has a simple zero at this root. This is local normalized-root existence/simplicity, not exhaustive root counting of the entire frequency region. A positive lower bound on Re z makes the reduced mode growing.

On the same frequency diamond certify a rectangular left inverse for A_j, with a fixed L0, delta_j=||I-L0 A_j||<1. Thus the reduced growing mode cannot lie in the homogeneous harmonic-compatible joint kernel. The actual W94 Gauss/skew rows only further constrain this kernel. This does not imply that the time-dependent subsidiary boundary system is well posed.

## Executed local diagnostic and remaining original-owner replay

Local transcription of the committed W95 scalar jets and wall-column formulas plus the W96 algorithm, Python/NumPy/SciPy/mpmath, OPENBLAS_NUM_THREADS=1, two runs each with timeout 90. First run with gamma=2^-40 and r=1e-7 refused root existence (eta=1.0522793517114395e-5) while joint injectivity passed. Second run with gamma=2^-43 and r=2e-6 passed:

    z0 = 0.4884243946168486 + 18.29849298709585 i
    |z0 - W93 midpoint| = 2.887858279127531e-6
    point A error = 4.331740615016689e-8
    box A error = 0.0063488751265976286
    derivative error = 0.001581777261583742
    normal analytic tail = 2.0502874668563645e-14
    eta = 1.3161406478902062e-6
    delta = 0.24116346484618217
    eta+delta*r = 1.7984675775825707e-6 < r
    delta_joint = 0.5256443872238706
    joint left-inverse norm <=174.53848475328022
    frame defect = 0.0002104254953428087

The arithmetic certificate passed in the transcribed local implementation; the committed checker imports and pins the literal W95 and original owner slices. The exact committed checker/full checkout is NOT yet executed. No claim of byte-identical replay, Dirichlet root existence, other k/t, glancing, physical or variable-time admission.

## Forced source image: original owner signs

The original all-sector solver has reduced acceleration source -2 N^2 Q_reduced. In y=(pack(p),pack(p_n)/s), s=k/t at this t,k, the forward normal ODE therefore has source (0,2 pack(Q_reduced)/s); in backward xi it is (0,-2d pack(Q_reduced)/s). For genuine frozen-frequency transformed source data, compute its zero-outer-data particular frame y_p by variation of constants. Do not reinterpret a finite variable-time source packet as a holomorphic spectral forcing without a separate transform justification.

At the wall evaluate the actual owner.boundary on zero response with original C,R to obtain g_src and acc_src. Its nn component is corrected by -2 V_n for total harmonic C_n=C_n^lin+V_n, exactly as solve_mode does. Form the 24-row source vector

    b_wall = [0_4, pack(g_src)[NEU]/s, acc_src/s^2, -V_wall/s],
    b_eff = b_wall - W [y_p;0_4].

For L=(L0 A_j)^(-1)L0, exact necessary-and-sufficient solvability for these 24 rows is (I-A_j L)b_eff=0; if so amplitudes are L b_eff. A nonzero compatibility residual must be preserved, never projected away by calling least squares a physical response. If a computed residual is interval-enclosed away from zero it certifies refusal; containing zero does not prove exact compatibility. Full Gauss, Israel skew, Ward, Bianchi, subsidiary incoming boundary and variable-time forcing still separately required.

Original source producer check_f8_original_retarded_all_sector.py already saves source.npz with normal-slice and full-clock checkpoints and optional immutable dense shared history. Its actual source arrays are not present among inspected PR changed paths or local files. W95's source receiver must consume that exact complete nonzero packet; its derivatives are spline diagnostics, not continuum enclosures. No source acceptance from the manufactured controls or from Q_reduced-Q+gauge_gradient alone (the latter is assigned by the producer).
