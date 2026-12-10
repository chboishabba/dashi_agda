# Original SU(2) retained quantum score diagnostic — 10 December 2026

Executed check_ym_p408_regular_score.py, Git blob e7b6f723a4a742a104a6d0aeff12de2f0ec6eb79, using the existing heat-bath helper functions transcribed locally with equivalent operations (helper file not claimed byte-identical). OPENBLAS_NUM_THREADS=1 timeout 90s. NumPy/SciPy double precision, analytic formula uses exact conditional integral; numerical tests are tolerance checks, not rational certificates. 32 burn sweeps, 48 observations per chain, three chains per geometry, total 288 observations. No certified mixing, independent equilibrium samples, continuum calibration or physical volume scaling.

q=0.8, k=1 lattice increment, j=T/4, beta-rescaled spatial slice average of the two spatial plaquette families involving direction 1. R is the exact quantum free-energy correction, R<=0. t increases from original measure (0) toward classical-minimum marginal (1); derivative is Cov(Q,R), not the sign of restoring the quantum term. Conditional marks are fixed at their ORIGINAL definitions.

| L^3 x T | beta | Q(0) pooled | Cov(Q,R_reg) | Cov(Q,R_low) | Cov(Q,R) | r>=3 fraction | score SD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4^3 x 16 | 2.3 | 7.459471769575393e-5 | -1.140787944570022e-4 | -3.125506343478025e-3 | -3.2395851379350285e-3 | 0.9604356553819444 | 8.467670426796644 |
| 4^3 x 32 | 2.6 | 1.2975696737564812e-4 | 2.969109808864822e-3 | -3.1064793895313545e-4 | 2.6584618699116848e-3 | 0.9944661458333334 | 7.873637162634024 |

Individual chain sample covariances (centered within chain; pooled estimates include between-chain variation):

| T | seed | Q | regular covariance | low-staple covariance | total covariance |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 410 | 0.0005399222166286053 | -0.001137837513497891 | -0.0015225333424367462 | -0.002660370855934645 |
| 16 | 411 | 0.00006736674900330966 | -0.0015985907589126252 | -0.0017255256910253542 | -0.0033241164499379877 |
| 16 | 412 | -0.0003835048125446531 | 0.003585582413301052 | -0.003715139573604672 | -0.00012955716030360666 |
| 32 | 430 | -0.0004826779739448507 | 0.0020040963510071677 | -0.0006101549829944066 | 0.0013939413680127582 |
| 32 | 431 | 0.0000629253351300049 | 0.00014706929544034864 | 0.001193707870855329 | 0.0013407771662956845 |
| 32 | 432 | 0.00080902354094179 | 0.004857029197671079 | -0.0015717968046555081 | 0.003285232393015565 |

Pooled reweighted Q and importance-weight effective sample size (not autocorrelation-corrected):

| t | T16 Q | T16 weight ESS | T32 Q | T32 weight ESS |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 7.459471769575393e-5 | 144 | 1.2975696737564812e-4 | 144 |
| .05 | -1.785835109720743e-5 | 121.31555679990134 | 2.7595117930225867e-4 | 123.74316497871497 |
| .1 | -3.38754007826103e-5 | 72.89711041810553 | 4.2223898707483546e-4 | 81.99586065871706 |
| .25 | -6.830493109510777e-5 | 8.57395090178795 | 6.26547921099186e-4 | 14.13062833762087 |
| .5 | -1.0004477603423458e-4 | 2.314790738009077 | 4.6112129211614214e-4 | 2.2102247750524566 |
| 1 | -1.1174425103292573e-4 | 1.3249947414282386 | 3.3963309665766776e-4 | 1.0757355528763293 |

Validation passed: 1000 sampled Bessel-score derivative comparisons (tolerance 2e-7), sign and flat endpoint checks, original directional-mask plaquette incidence, signed filter constant-shift invariance, lag-resolved covariance sums reproduce whole score for all pooled and individual runs. The full JSONL output was retained locally; this committed table is an extracted summary, not a byte-identical copy. Full local JSONL Git-style blob hash 2b10b0550461bbbc08e83a716ef3917d856345ca. No statistical significance or sign theorem inferred. At t=1 weight concentration is near one observation; the reweighted endpoint is not resolved.
