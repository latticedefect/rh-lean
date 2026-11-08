# Independent review of the V116 analytic reduction

2026-10-29. Reviewed the complete source of `OscillatoryPairs.lean`,
`PolynomialSublevel.lean`, `PolynomialSublevelFibers.lean`, and
`MultivariatePolynomialSublevel.lean`. No substantive mathematical or
model-normalization error found. This is a semantic review; the root's
fresh full build is the separate kernel-validation record. No Lean source
was edited for this review.

## Actual pair overlaps and shell normalization

`pairOverlap` integrates the conjugate of the first rotated actual clock
times the second rotated actual clock against the V115 probability sphere
measure. It uses the original complete shell subtype and its actual
normalized rotations. It does not replace the clock with a freely chosen
state or a phase-torus average.

`shellAmplitude_eq_pairSum` has the correct factor \(r_n^{-1}\), since the
shell operator is normalized by \(r_n^{-1/2}\). Both summations run over
ordered pairs of all shell elements. `collision_indicator_count` counts
exactly those same ordered pairs, including all diagonal and antipodal
multiplicities.

For a colliding pair, the continuous sphere norm profiles agree
pointwise. Their actual clocks therefore agree pointwise, including the
chosen totalized value at zero field norm. The clock has modulus one
everywhere, so `pairOverlap_eq_one_of_collision` is exactly one under the
probability measure. No omitted null-set assumption or division by the
field norm is needed at this step.

`shellAmplitude_sub_collision_eq` consequently subtracts precisely

\[
 L_n=\#\{(k,l)\in S_n^2:\text{profiles collide}\}/r_n.
\]

The remaining sum contains only actual noncolliding overlaps. Although
individual overlaps can be complex, the identity with the embedded real
amplitude difference is exact; no individual reality assertion is used.

`shellAmplitude_error_of_pair_bound` explicitly assumes a common bound

\[
 \|\texttt{pairOverlap}(k,l)\|\le E
 \quad\text{for noncolliding pairs},\qquad E\ge0.
\]

The triangle inequality costs at most \(r_n^2/r_n=r_n\), as stated.
`shellAmplitude_error_quartic_of_pair_bound` then uses the actual
`ShellGrowth.shell_card_quartic_bound` to replace that factor with
\(25^8n^4\). Both are valid conditional summation lemmas. Neither proves
the input pair bound, decay with height, or signed prime cancellation.

## One-variable sublevel estimate

The measure is ordinary, unnormalized Lebesgue length on
\([-1,1]\), whose total mass is two. The theorem assumes total univariate
degree at most \(d\), with \(d>0\), a threshold \(\epsilon\ge0\), and a
positive lower bound \(\delta\) for at least one monomial coefficient.
It proves

\[
 |\{x\in[-1,1]:|P(x)|\le\epsilon\}|
 \le (C_d\epsilon/\delta)^{1/d},
\]

where `sublevelConstant d` is an explicit finite positive constant
depending only on \(d\). It needs neither an upper bound on the other
coefficients nor a normalization of the polynomial's supremum.

The separated-point construction uses exclusion intervals of length
\(2h\), then Lagrange interpolation transfers the small values to the
fixed integer grid \(0,\ldots,d\). Those grid points can lie outside
\([-1,1]\); `eval_le_of_separated` explicitly covers the required larger
range \([0,d]\) and uses the valid numerator bound \(d+1\). Thus this is
not an implicit assumption that the interpolation nodes are the fixed
grid. The choice \(h=m/[4(d+1)]\) is conservative and gives the stated
constant. Zero sublevel measure and zero threshold are covered. Constant
polynomials are included under any positive degree bound.

The auxiliary separated-point lemma does not assume measurability of its
set, which is harmless: it uses the outer-measure union bound and all sets
are bounded. The actual polynomial sublevel set is closed inside a finite
interval. All uses of `volume.real` in the resulting theorem concern a
finite measure, so no infinity-to-zero conversion changes the claim.

## Fiber split and multivariate cube

`polynomial_fiber_sublevel_bound` is a generic Fubini lemma for a finite
base measure. Its two measurability hypotheses are explicit. It divides
the base into the strict bad set \(|a_k|<\eta\) and its complement, where
\(|a_k|\ge\eta>0\), applying the proved one-variable estimate only on the
latter. Bad fibers cost their full length two. The good-fiber contribution
is bounded by the constant times the full base mass, a valid conservative
bound. It does not silently assume a coefficient lower bound on every
fiber.

`MultivariatePolynomialSublevel` instantiates those measurability
hypotheses from actual polynomial continuity. `cubeMeasure n` is the
product of \(n\) restricted interval measures, with mass \(2^n\), not a
probability cube. `cube_sublevel_eq_fiber` proves the measure-preserving
coordinate split, including the coordinate swap and the restriction in
the last variable. There is no missing factor of two.

The polynomial slicing uses `finSuccEquiv`: coordinate zero is the
univariate variable, and the tail coordinates are the base. Evaluation
and coefficient identities are exact. A total-degree bound at most \(d\)
passes to both the fiber polynomial and its coefficient polynomials;
`sliceCoefficient_has_large_coeff` transfers the selected monomial
coefficient to the corresponding slice without loss. The total-degree
hypothesis is stronger than a bound of \(d\) separately in each variable,
but suffices for the intended degree-thirty chart polynomials once that
chart bridge has been proved.

The completed quantitative endpoint here is the exact recurrence

\[
 \mu_{n+1}(|P|\le\epsilon)
 \le 2\mu_n(|P_k|<\eta)
 +2^n(C_d\epsilon/\eta)^{1/d}.
\]

At the time of this four-module review, dimension induction was still
pending. It was subsequently completed in `PolynomialSublevelInduction.lean`
with the weaker positive exponent \(1/(2^n d)\); that new module's independent
review is recorded in `REVIEW-mathematics.md`. The seven-variable degree30
specialization is \(1/3840\). The cube measure is still not the
sphere measure: the sphere-chart numerator, coefficient separation after
coordinate changes, Jacobian bounds, and integration by parts remain
additional actual-model obligations.

These modules and the completed actual profile-separation theorem fit
together without a normalization conflict. Their present composition
does not yet establish the uniform pair-overlap estimate, and even that
estimate would control the positive return amplitude rather than prove
the original signed Mangoldt gate bound.
