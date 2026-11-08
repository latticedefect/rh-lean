# V117 proof boundary

This checkpoint formalizes two algebraic links in the existing V113 route.
It is not a new signed mechanism or a completed sphere estimate. The final
reproducible build, all named declaration axiom reports, unchanged prerequisite
hashes and two independent source reviews are recorded in `VALIDATION.json`.

## Completed Lean claims

1. `MetricPolynomialSeparation.lean` uses the existing metric weights
   `(1,2,3,6,1,2,3,6)` and physical complete-shell lifts. Substitution by
   `a_i=1/sqrt(weight_i)` has an exact coefficient formula and polynomial
   derivative chain rule. The orthonormal profiles evaluate to the actual
   `sphereRotationProfile`, rather than a newly assumed model.
2. For every n≥1 and every actual noncolliding same-shell pair, some
   orthonormal cross-gradient coefficient has magnitude at least
   `(6^16*12^16)^(-1)*n^(-8)`:
   `orthonormal_clock_noncollision_coefficient_separation`.
   Each component is homogeneous of degree15. The evaluated vector has
   Euclidean inner product zero with its radial vector, proved by
   `orthonormalClockCrossGradient_inner_radial`.
3. `StereographicPolynomial.lean` defines both signed charts on the existing
   `ClockSphere`. For homogeneous degree d, its seven-variable numerator N
   satisfies `N(w)=(1+sum w_j^2)^d*P(chart(w))` and has degree≤2d. The two
   closed hemispheres cover the actual sphere; their inverses lie in the
   unit ball and hence in `[-1,1]^7`. Degree15 is odd under the antipodal map.
4. `ActualStereographic.lean` specializes these identities to the actual
   degree15 orthonormal cross-gradient (numerator degree≤30) and actual
   degree8 physical shell profile. The denominator powers are15 and8.

No statistical calculation is used in these proofs. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit covers
definitions and helper theorems too; its declaration count is not a count of
independent discoveries.

## Still open

- A uniform lower bound for a stereographic numerator coefficient from the
  orthonormal coefficient gap. The current chart degree and evaluation
  identities do not establish that bound.
- Comparison of the actual probability `sphereMeasure` with ordinary chart
  volume. Coverage alone is not a Jacobian or measure theorem.
- Combining those links with V116's proved seven-variable sublevel estimate
  to obtain the stated uniform sphere small-gradient estimate.
- Identifying the logarithmic phase's analytic differential on its valid
  domain; the polynomial chain rule and radial orthogonality alone do not do
  this. Smooth cutoff extension, integration by parts and the pair-overlap
  bound remain subsequent links.
- Uniform desert transfer, the distinct signed every-height upper bound,
  and an actual-zeta RH implication with exactly the target quantifiers.

The next formalization is numerator coefficient control and chart measure
comparison. The signed bound still requires discovery; positive source
energy and covariance identities containing the unbounded gate do not supply it.
