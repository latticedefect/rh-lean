# V116 proof boundary

The completion standard is full Lean proof over the intended objects.

| Claim | Declaration / file | Status and remaining inputs |
|---|---|---|
| Same-height actual return | V115 `fullNormRatioReturn_eq` | Already complete for every n≥1 and real t. |
| Same-height complete weighted observable | V115 `actualReturnGate_eq` | Already complete with all prime powers. |
| Actual profile maximum is 1 | `sphereRotationProfile_maximum` | Complete; true sphere rotations and original field norm. |
| Actual polynomial representation | `normalizedClockPolynomial_eval_physical` | Complete; exact D=12^8 n^4 and degree 8. |
| Cross-gradient degree and radial identity | `clockCrossGradient_totalDegree`, `clockCrossGradient_radial_zero` | Complete; covector coordinates, not yet the weighted sphere-gradient bound. |
| Vanishing cross-gradient iff actual collision | `clockCrossGradient_zero_iff_collision` | Complete for k,l in the same complete shell. |
| Actual noncollision coefficient gap | `clock_noncollision_coefficient_separation` | Complete: some coefficient ≥(12^16 n^8)^−1; no assumed nonvanishing. |
| Actual amplitude error decomposition | `shellAmplitude_sub_collision_eq` | Complete finite integral identity. |
| Pair-bound-to-amplitude reduction | `shellAmplitude_error_quartic_of_pair_bound` | Complete conditional reduction; per-pair analytic bound remains an input. |
| One-variable sublevel measure bound | `sublevel_measure_le` | Complete for all real polynomials under explicit degree and coefficient hypotheses. |
| Actual cube dimension split | `cube_sublevel_split` | Complete Fubini reduction; no arbitrary measurability premise. |
| Degree and coefficient inheritance in slices | `slicePolynomial_degree`, `sliceCoefficient_degree`, `sliceCoefficient_has_large_coeff` | Complete. |
| Every finite dimension's sublevel rate | `multivariate_sublevel_measure_le` | Complete for ε,δ>0; exponent1/(2^m d), explicit finite constant and ordinary Lebesgue-box measure. |
| Seven-variable degree30 sublevel rate | `seven_variable_degree_thirty_sublevel` | Complete with exponent1/3840. Applying it to actual sphere-chart coefficients remains open. |
| Uniform actual off-collision oscillatory bound | Not yet declared | Incomplete; chart constants, cutoffs, integration by parts. |
| Uniform desert transfer | Earlier conditional transfer plus actual finite bound | Incomplete until actual analytic input is proved. |
| Original fixed-height Mellin bound implies RH | `Generations.riemannHypothesis_of_twisted_bound` | Existing theorem freshly rebuilt unchanged; its arithmetic bound remains an input. |
| Decay of explicit fixed-ordinate kernels | `finiteZeroKernel_uniform_small` | Complete scoped kernel result; not a zeta explicit formula or a refutation of gate-to-RH. |
| Signed desert inequality and its implication to RH | No completed declaration | Incomplete. Height connection is intact. |

Namespace `DesertOctavian` contains the actual-profile and amplitude work;
`DesertPolynomialSublevel` contains the polynomial measure work;
`DesertTargetAudit` contains the explicit kernel estimates. Source file
names are not extra Lean namespaces.
