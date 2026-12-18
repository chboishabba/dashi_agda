# Paper 9 — conditioned signed carry-return and orbit energy, 1 December 2026

Parent proof: Paper9DecimalCarryReturnEnergy20261201.md. Source: actual certified moving Chudnovsky corners, existing literal Mathieu 720-action orbit construction and ranked matching. Classical Cauchy–Schwarz, positive-part inequality, finite convolution and finite interval counting; DASHI contribution is indexed original-source transport and retained orbit residuals. JMD architecture separately attributed. No kernel or normality claim.

## Word-conditioned signed energy

Use N starts, width m, B=10^m, and x_{j,w}=1_{w_j=w}. Pad x and the length indicator by zero outside the N starts. Set z_{j,w}=B x_{j,w}-1 on those starts and zero outside. For H<=N, W=N+H-1, write y_{i,w}=sum_{r<H} z_{i+r,w} over the padded windows; D_w=B C_w-N. Then sum_i y_{i,w}=H D_w. With K_{h,w}=sum_{j<N-h} x_{j,w}x_{j+h,w} and L_{h,w},R_{h,w} the two truncated singleton masses on those paired ranges, expansion gives

E_w=sum_i y_{i,w}^2
   =H[(B^2-2B) C_w+N]
     +2 sum_{h=1}^{H-1}(H-h)[B^2 K_{h,w}-B(L_{h,w}+R_{h,w})+(N-h)].

Both endpoint marginals are required; they cannot be replaced by the whole mass. sum_w E_w is the existing V_H. By Cauchy H^2 D_w^2<=W E_w; at a bottleneck word U=-D_w, so H^2 U^2<=W max_w E_w. This conditional energy uses singleton masses as well as pair events.

## One-sided deficit bound

Put T_w=sum_i max(0,-y_{i,w}). The two signed channels are retained in y; the selected observer is its negative part. Since -sum_i y_{i,w}<=T_w, H U<=max_w T_w. Moreover T_w^2<=W E_w. Integer U<=floor(max T/H). The finite bound needs actual local word masses, not only pair returns. It is tighter than the scalar Cauchy bound, but does not make the unknown cancellation estimate automatic. Native OneSidedWindowExact writes the convolution mass identity and directed bottleneck inequality using an additional terminal zero window (N+H instead of W), which leaves T unchanged.

## Orbit geometry and cross covariance

On an actual orbit O of size k, in each padded window let c_w be its word count, l the number of actual starts, and C_O=sum_{w in O}c_w. Let A_w=k c_w-C_O and F_O=B C_O-k l. Then k y_w=B A_w+F_O, sum_{w in O} A_w=0. Consequently

k^2 E_w=B^2 sum_i A_w^2+sum_i F_O^2+2 B sum_i A_w F_O.

The cross term can be either sign for an individual word and may not be discarded. It cancels exactly when summed over the whole orbit, giving

k^2 sum_{w in O} E_w=B^2 sum_{w in O,i} A_w^2+k sum_i F_O^2.

Also k T_w<=B sum_i max(0,-A_w)+sum_i max(0,-F_O). This split is a sufficient budget, not always the sharpest one. Use the literal existing 720-element simultaneous digit action, not independently selected permutations at each time. Both within and between must be controlled to transport through the existing Mathieu BIDI. No assumption of time-equivariance of that finite group action.

## Pair-only upper occupancy and complementary lower bound

For the uncentered indicator padded window count u_i, sum_i u_i=H C_w and sum_i u_i^2=H C_w+2 S_w with S_w=sum_{h<H}(H-h)K_{h,w}. Thus H^2 C_w^2<=W(H C_w+2 S_w). Solve the quadratic for an integer upper bound

C_w<=M_w=min(N,floor((W+sqrt(W^2+8 W S_w))/(2 H))).

Integer floor square root before division is exact. Also C_w>=max_h K_{h,w}. By total count conservation, C_w>=max(0,max_h K_{h,w},N-sum_{v!=w} M_v). This does not use C_w in the certificate itself (it is independently checked in the diagnostic). It is often loose because the complement accumulates errors from many words. It is not interchangeable with the stronger local negative-part consumer.

## Exact reference interval count; fixed-lag target

For Haar reference x in [0,1), equal word w at positions 0 and h is the union of half-open intervals [q/(B*10^h),(q+1)/(B*10^h)), with

w*10^h<=q<(w+1)*10^h, q mod B=w.

The number of such q is floor(((w+1)*10^h-1-w)/B)-floor((w*10^h-1-w)/B). If h>=m it is 10^(h-m), so reference measure 1/B^2 for each word. If h<m it is 0 or 1 according to the overlap condition w mod 10^(m-h)=floor(w/10^h). There are exactly 10^h compatible words; aggregate same-word measure is 1/B at every positive h. Short-lag word-specific baselines must not be set blindly to 1/B^2. These reference counts are not actual source equidistribution.

A useful weakening of the previous growing-H obligation: only fixed lags need a limsup estimate. Suppose for a fixed width B and every fixed h>=m the actual source has limsup_N K_h(N)/N<=1/B. Fix H>=m first. Then the finitely many h<m contribute O_m(H) to the bracket V_H/(BN), and the remaining terms have nonpositive limsup. More explicitly R_h/N<=B-1 for the short lags and limsup R_h/N<=0 for h>=m, so

limsup_N V_H/(NH^2) <= B(B-1)[1+2(m-1)]/H.

Since W/N tends to 1 with H fixed, the previous aggregate inequality bounds limsup (U/N)^2 by (B-1)^2[1+2(m-1)]/H. Let H tend to infinity AFTER N; U/N tends to zero. No uniform-in-growing-lag estimate is required for this sufficient route. Likewise, word-specific limsup K_{h,w}/N<=1/B^2 for every fixed h>=m gives limsup C_w/N<=1/B via the pair-only quadratic and H->infinity; total mass then gives all lower bounds. Both hypotheses are unproved for pi. No inferred normality from reference interval geometry, finite source counts or arithmetic convergence.

For actual certified rational corner a/d, K_{h,w} is the exact count of j<N-h for which r_j=(10^j a) mod d lies in those intervals; use cross multiplication with the literal half-open endpoints, equivalently the signed joint (delta,t) event of the parent proof. The remaining analytic problem is an upper bound on the source occupancy of these explicit interval unions for fixed h. The source changes with N. Do not substitute a full modular orbit or an independent random seed.
