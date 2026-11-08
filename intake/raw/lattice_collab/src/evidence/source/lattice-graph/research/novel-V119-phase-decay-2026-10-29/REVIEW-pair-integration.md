# Independent review: actual pair integration and explicit escape cost

Reviewer: `/root/desert_norm_transfer`, independent of the authorship of
`PairIntegration.lean`, `PairLocalization.lean`, and `RotationFrame.lean`.
Reviewed the final `PairIntegration.lean` source, its frame and smooth-function
dependencies, and the actual phase orientation. **Pass: no mathematical or
scope correction is needed.** This is a source-level semantic review. Root's
fresh release build, transitive axiom audit, and manifest remain the separate
kernel-evidence checkpoint; the in-progress `lean-full-check.log` is not treated
here as a completed final build.

## Finite frame and phase normalization

`escapeCoefficient_phase` (lines 9–21) uses the ordered 64-term coordinate
frame. Its reconstruction is `2V` on the unit sphere for tangent V; the factor
`1/2` in `escapeRotationCoefficient` therefore gives exactly V. Applying the
actual phase differential and the proved escape identity gives precisely the
cutoff, with no extra factor 2, 8, or shell cardinality.

The actual phase is `(log q_k-log q_l)/8`, dictated by the original integrand
`conj(clock_k)*clock_l`. Its differential has the positive cross-gradient sign
`F_kl/(8*q_k*q_l)`. Consequently differentiating `a_ij*exp(i*t*psi)` produces
`exp(i*t*psi)*D(a_ij) + i*t*a_ij*exp(i*t*psi)*D(psi)`, with the same sign used
in `escape_divergence_identity` (lines 38–65).

## Profile zeros and global integration

The identity handles profile zeros separately. For actual shell lifts,
nonnegative profile vanishing implies zero profile differential and hence
zero cross-gradient. The cutoff and coefficient functions vanish on a
neighborhood, and the full Frechet derivatives of both the coefficients and
their oscillations vanish there. Thus lines 46–53 do not differentiate the
total logarithm at zero or invoke an invalid quotient rule.

The global smoothness of each `escapeOscillation` gives C1 regularity and
continuous tangent derivatives on the compact sphere. The finite 64-term
sum is integrable, and every term integrates to zero by the proved actual
sphere rotation identity; diagonal generators are zero. The localized
oscillation is also integrable. The divergence-times-phase integrand is
shown integrable as the difference of those two integrable functions
(lines 81–108), so no unsupported integration of the logarithmic phase is
being used.

Integrating `S = D + i*t*localized` and using `integral S = 0` yields

    i*t*localizedPairOverlap = - integral(exp(i*t*psi)*escapeDivergence).

The negative sign at lines 67–110 is therefore correct.

## Cost, height factor, and final quantifiers

`escapeDivergence_continuous` and `escapeDivergence_abs_integrable`
(lines 29–36 and 117–120) prove that the actual absolute-divergence integral
is finite, including without shell assumptions. The cost is not a default
Bochner value for an unproved integrable function. Its nonnegativity is
proved, and it contains no height parameter.

The norm of the exponential is one and the norm of `i*t` is `|t|`. Hence
`localizedPairOverlap_norm_mul_height` states the correct inequality for
every real t, including zero. Division by height occurs only in the final
theorem under the explicit premise `t != 0`.

`actual_pairOverlap_bound_by_escapeCost` (lines 144–159) quantifies one
absolute positive constant before all n, lifts, cutoff values and heights.
It covers every n>=1 and every pair in the actual complete shell. The
noncollision premise is needed for the previously proved uniform
small-gradient/localization error; it is not an assumption of the exact
integration identity. Every epsilon>0 and every nonzero real t are allowed.
The triangle inequality combines the genuine localization bound at threshold
`2*epsilon` with the exact cost bound, giving precisely

    ||pairOverlap|| <= C*(n^8*(2*epsilon))^(1/3840)
                       + escapeCost(n,k,l,epsilon)/|t|.

## Remaining obligation

The cost is concrete and finite but is not yet estimated uniformly in n,
k, l, and epsilon. This module proves the actual integration-by-parts/cost
decomposition, not a uniform oscillatory power rate, a uniform polylogarithmic
transfer theorem, a signed arithmetic upper bound, or RH. A quantitative
uniform derivative-cost estimate remains the next analytic input.
