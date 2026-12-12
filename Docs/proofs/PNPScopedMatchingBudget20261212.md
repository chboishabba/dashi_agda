# Scoped matching budgets and delayed global witness pull (2026-12-12)

Research direction Johl Brown / DASHI; agent-assisted. Reuse §164 actual mode10 signed trail, dirty rows and original CNF ingress, preceding joint matching capacity and matching-region contracts, §85 source-authorized scope/guard interval as a methodological donor. Classical assignment duality, Hall augmenting paths, nonnegative resource accounting and branch-and-bound; no new general algorithm priority. Entry #1548 8b42bfb1.

## Exact inherited slack budget

For a conditioned scope with active original triples, independently verified matching dual u,v and third-row weights w yield nonnegative slack s_j=w_c-u_a-v_b on every active original column, and budget B=sum(w)-sum(u)-sum(v) over the live rows. Every completion of this scope pays exactly B. Every descendant selected column was active at the scope (active sets only shrink on descent); subtract its slack on select, restore on rollback. Thus residual budget b=B-sum(selected slacks since scope). If b<0 or a prospective phase batch spends >b, no original completion exists. This applies to non-tight duals as well as tight faces. A certificate is scoped to its creation prefix; remove it on return from that visit, never attach it to a sibling above its creation scope. Multiple certificates are independent necessary conditions, not additive budgets.

For each partition separately, let m_r be minimum retained slack among active original alternatives for a live row r. Every completion chooses exactly one column for each row of that partition, so sum m_r<=b. The maximum of the three sums is safe, their sum is not. Sparse realization: only rows with positive-slack postings can have positive minima. If the number of active positive postings equals the actual current degree and is nonzero, their minimum contributes; otherwise the lower bound is zero. Existing zero-row closure handles absent support. No fresh matching needed for this floor. Agda ScopedMatchingBudget in the existing PNPHyperfabricConsumerExact owner bff2ad89 proves append-sum, prefix bound, unique residual budget and pointwise partition-floor monotonicity, conditional on original source payment normalization. Kernel unrun.

## Actual mode10 attachment

Existing scripts/check_pnp_owner_partition_repair_20261210.js extended with optional dualOptions, no default promotion. Verify contiguous three-part incidence from actual pulled rows, refuse the extra arm otherwise. At bounded periodic stable nodes, pull active original columns/live rows, call existing weighted matching, verify residual witness or dual, and independently replay a Hall deficiency if matching fails. Retain up to four nontrivial certificates, apply/undo with actual selected/forced columns, release scopes LIFO. Audit recomputes prefix spend from the actual selected sequence. Before attempting a phase bundle, check all retained budgets; at stable node check negative remaining budget and optional sparse partition floor. Positive suffix replay checks original residual and final source cover. Internal failure does not publish a portable CNF UNSAT proof; exhausted public status remains UNKNOWN.

Initial maxRows30/period8/probes1 triggered no calls; maxRows60/period16/probes1 almost no calls. Broader maxRows90/period32/probes2/retain4/floor enabled all six; each still regresses. Source-global matching is distinct: after 128 actual recursive visits, once only, try up to three zero-weight matching projections of the original pulled source, not the current prefix. If a complete original cover is found, store it independently of local chosen prefix and replay against the original source. Otherwise resume the unchanged current branch without restart. It cannot use a global witness as a local suffix. Query work charges root decision, matching and replay. Native instruction/bit clock and general polynomial success remain unpaid.

## Executed receipts

Actual committed source 57adf272/5677e047/6d4b3f04; campaign 5fd92d23. Fetched and reexecuted committed bodies (owner blob 9a56309b056c947fa89e959c8633171023c2b56f, campaign cf9f1fc0819b56ed7081623597b265192e42acfa) in isolated JS. 500 small tripartite sources,471418 exhaustive original assignments,106 inhabited/394 exhausted UNKNOWN; 79 retained budgets,1 prospective pruning,286 independently verified Hall failures,108 dual exclusions,106 paired exact/one-short budget checks. Broad six dense conditions: 243 retained certificates, 9 prospective skips (2+1+4+1+1),2 floor prunes,3 Hall failures,12 fresh dual exclusions,13200 selected/undo updates. All six original CNFs verified for all three arms. Query work (mode10 meter; common normalization/ingress separately recorded in campaign):
| k,t | original mode10 | scoped dual | delayed global portfolio |
|---|---:|---:|---:|
|40,0|1060277|3549658|1253111|
|40,1|38984|83449|39945|
|48,0|370488|849473|646500|
|48,1|4432715|7783206|243749|
|64,0|13399388|13458353|378853|
|64,1|6495057|6728703|589160|
Totals 25796909 /32452842 /3151318. Three global wins at node128; k64t0 baseline12673 nodes. All three global wins paired exact/one-short cap verified. Scoped dual gives no net dense improvement. Portfolio gains are original-order dependent: two independent within-part row relabels per source, all 12 baseline and portfolio witness, 0 global shortcuts; aggregate 28748805 ->32552558, 13.23% regression. Not a robust acquisition improvement. The previous 315-source signedTrailCampaign (143404 assignments,1260 comparisons,772 caps) rerun unchanged. No CI, native kernel, merges or default policy changes. No universal successful bound.

## Remaining

C1 controlling obligation is still robust affordable acquisition on interacting sources. Do not count repeated weighted scans as progress in resource efficiency; preserve conditional budget theorem and only apply if source-driven admission predicts savings. Next candidate: exploit signed chart contraction to expose genuinely small exact residual factors and reuse existing source-linear constraints rather than periodically solve broad unchanged matching relaxations. C2 complete literal refinement and clock, H1/H2/S1 unchanged, D=1440 max(1,p)^2. No endpoint promoted.
