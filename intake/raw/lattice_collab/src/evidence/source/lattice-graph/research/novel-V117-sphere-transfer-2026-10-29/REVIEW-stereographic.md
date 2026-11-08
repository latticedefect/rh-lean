# Independent semantic review of the V117 stereographic bridge

Reviewer: metric/coefficient worker (`/root/desert_norm_transfer`), independent
of the stereographic author. Reviewed the frozen `StereographicPolynomial.lean`
and its separate `ActualStereographic.lean` consumer, including their source
proofs and the clean `stereo_check.log` and `actual_stereo_check.log`. The logs
contain only the declared standard axioms. Root's fresh build and manifest
remain the release evidence.

No correction is needed at the statements' present scope.

## Chart convention and domain

`StereographicPolynomial.lean:14` multiplies **all eight** coordinates by the
sign `s`, not only the leading coordinate. For `s²=1` it is

    (s(1−|w|²), 2sw)/(1+|w|²).

The inverse at `:157`, `w_j=s y_(j+1)/(1+s y_0)`, matches this convention.
The hemisphere premise `0≤s y_0` makes its denominator strictly positive.
The norm calculation at `:109` proves membership in the existing Euclidean
`ClockSphere`; no second sphere or weighted-coordinate replacement is used.
The inverse identity at `:191` and radius bound at `:176` give full coverage
of the sphere by two closed-hemisphere images of the unit ball (`:218`).
The coordinate bound at `:209` places those inverse images in the seven-cube.
The equator may belong to both charts; the coverage statement neither assumes
nor claims disjointness.

## Polynomial identities

The polynomial substitution at `:26` is exactly the chart numerator. The
denominator is always positive for real `w`. Homogeneity is used at `:58`
to show

    numerator(w) = (1+|w|²)^d P(chart_s(w)).

The degree estimate at `:87` is `≤2d`, not an equality that could fail through
cancellation. Its specialization at `:139` is degree at most 30 for a degree15
homogeneous component. The oddness theorem at `:144` is a genuine consequence
of degree15 homogeneity and can later be used to compare the two hemispheres.
It is not currently used to assert any quantitative coefficient or supremum
bound.

## Actual-object consumer

`ActualStereographic.lean:10` instantiates the generic numerator with the
metric-correct actual cross-gradient from `MetricPolynomialSeparation`.
Its evaluation theorems retain the complete denominator power15 and the
actual Euclidean vector component. Its final theorem evaluates the degree8
physical profile as the existing `sphereRotationProfile` of `physicalVec k`.
Thus the scaling is `k/12`, and the shell premise remains the canonical
complete shell. There is no representative selection or assumed profile
agreement.

## Remaining boundary

These modules prove exact algebra, degree bounds, actual sphere membership,
and hemisphere coverage. They do not prove that a large original coefficient
forces a large chart coefficient, that chart volume dominates the normalized
sphere measure, or that a small-gradient set is small in sphere measure. They
also do not provide the logarithmic phase gradient identity, smooth cutoff,
integration-by-parts estimate, uniform pair decay, signed gate bound, or RH
implication. Their documentation correctly keeps those obligations open.
