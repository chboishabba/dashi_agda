# Paper 9 — original carry-return energy bound (1 December 2026)

Source: existing exact Chudnovsky moving carry owner, not an independent digit oracle. Classical finite Cauchy–Schwarz / van der Corput averaging; DASHI contribution is the literal indexed source attachment, signed return channels and exact finite receipt. JMD/meta-introspector source architecture separately attributed. No proof of normality, no kernel acceptance.

## Literal modular return

Let a/d be the certified lower corner at the requested finite depth, r_j = (10^j a) mod d, B = 10^m with m>=1, w_j=floor(B r_j/d), t_j=B r_j mod d. For lag h>0 put delta=(10^h-1)r_j mod d. The next residue is (r_j+delta) mod d. Two original cylinders coincide iff

* B delta + t_j < d (forward), or
* B(d-delta) <= t_j (backward).

Indeed r_j and r_{j+h} differ by delta or delta-d. Equality of the floor requires the shifted within-cell remainder to stay in [0,d). Conversely either inequality implies the shifted residue stays within the same original cell, hence no additional modular wrap is possible. The two cases are disjoint since B>=2. The endpoint inequality is strict on the upper side and weak on the lower side. A near-return alone only bounds circular distance; it is not sufficient because the cell boundary can be crossed.

Define K_h = number of j in [0,N-h) with equal words, using these disjoint channels. All words, repeated visits, exact zeros, and orientation are retained. No periodic extrapolation.

## Padded finite lag-energy bound

For each start j=0..N-1 let z_j = B e_{w_j}-1 in Z^B, with e the one-hot vector and 1 the all-ones vector. Extend z by zero outside [0,N); this is zero **observation mass**, not a digit zero. D=sum z_j is the original signed discrepancy vector. For 1<=H<=N define y_i=sum_{r=0}^{H-1} z_{i+r} for i=1-H,..,N-1. There are W=N+H-1 windows, with partial endpoints retained. Every source z_j appears exactly H times, so sum y_i=H D.

Inner product z_j dot z_k = B(B*1_{w_j=w_k}-1), diagonal B(B-1). Expanding squared norms and grouping by signed lag gives exactly

V_H = sum_i ||y_i||^2
    = B [ NH(B-1) + 2 sum_{h=1}^{H-1}(H-h)(B K_h-(N-h)) ].

There is no wrap correction. Each pair at lag h appears H-h times. All centered source mass is retained, including negative correlations.

By finite Cauchy–Schwarz, H^2 ||D||^2 <= W V_H. Let U=N-B min_w C_w; some component of D equals -U and sum D=0. Applying Cauchy–Schwarz to the B-1 remaining components gives B U^2 <= (B-1)||D||^2. Combining:

B H^2 U^2 <= (B-1)(N+H-1)V_H.

Thus V_H supplies a quantitative finite lower-occupancy certificate without using the global minimum count in the bound. For all fixed widths, a source-specific proof that V_{H(N)} / (N H(N)^2) -> 0 for some H(N)->infinity, H(N)<=N, suffices for normality. In particular a weighted signed return bias bound o(N H^2) plus H->infinity suffices. It is not supplied by the finite test, and cannot be inferred from denominator size, near returns, or abstract group action. The actual source residual is the joint (delta,t_j) cylinder event, not just the multiplicative orbit of delta. Direct proof of this weighted estimate is a research obligation, not an equivalent interface asserted solved.

The old cyclic calculation is retained as a comparator; cyclic wrapping is artificial and its worst-case allowance made all tested bounds vacuous. The padded certificate avoids this allowance. Independent sliding count energy, exact squared rational bounds, original signed residue channels at h=1,2,5,16,64, and periodic/clustered/zero controls are checked by the diagnostic. Numerical square roots are presentation only.
