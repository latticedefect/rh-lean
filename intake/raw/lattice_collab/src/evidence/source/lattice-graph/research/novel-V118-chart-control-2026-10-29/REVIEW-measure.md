# Independent review of the actual sphere/chart measure comparison

Reviewer: `/root/desert_norm_transfer`, independent of the author of
`SphereChartMeasure.lean`. Reviewed the frozen source and clean local
`sphere_measure_check.log`. No correction is needed. Root owns the subsequent
fresh build, comprehensive axiom audit and release manifest.

The endpoint `sphereMeasure_chart_comparison` is a proved estimate for every
measurable subset A of the existing `ClockSphere`, with a fixed finite
nonnegative constant. It is not an assumed Jacobian formula.

1. `chartConeCoordinates` maps eight ordinary real coordinates `(r,w)` to
   `r*stereoCoordinates(s,w)`. Both source and target of this intermediate map
   carry the ordinary finite-product norm. The denominator is positive
   globally, so the actual rational map is C1. The closed coordinate box is
   compact and convex; the applied C1-to-Lipschitz theorem supplies a fixed
   constant on this box for each sign.
2. The Lipschitz image estimate is applied to eight-dimensional Hausdorff
   measure with its explicit equality to ordinary volume on `Fin 8 → ℝ`.
   The exponent is 8. Only the separate `volume_toLp_image` step changes from
   product coordinates to `ClockEuclidean`, and that step uses the existing
   volume-preserving equivalence. There is no silent substitution of the
   product norm for Euclidean sphere measure.
3. `chartConeDomain E` is exactly `(0,1)×E` with its radial coordinate in slot0.
   Its volume equals the seven-dimensional volume of E because the interval
   has length1. The proof supplies measurability of E where required. The
   inverse image of a measurable sphere set, intersected with the compact
   chart box, is measurable.
4. `hemisphere_cone_subset` uses the V117 inverse with all coordinates carrying
   the sign s. The hemisphere condition gives the correct inverse chart,
   radius≤1 and hence membership in the cube. It realizes every radial point
   above A in that hemisphere as an actual cone-map image. Surjectivity from
   the entire cube is unnecessary for this upper bound; extra image points
   cannot reverse its direction.
5. `Measure.toSphere_apply'` supplies the factor8 for the raw sphere measure.
   The finite nonzero raw measure is normalized by its actual total mass.
   `sphereNormalization_coe` explicitly proves nonzero total mass before
   converting the NNReal reciprocal to ENNReal; no zero/infinity reciprocal
   corner case is hidden.
6. The two closed hemispheres cover the entire sphere. The final proof uses
   subadditivity, so their equator overlap needs no zero-measure assertion.
   Combining two fixed constants retains a constant independent of A, the
   shell, its lifts and height.

The measure comparison is sufficient for the new `SphereSublevel.lean`
assembly. It does not assert differentiability of the logarithmic clock at
its zero set, a cutoff/divergence bound, an integration-by-parts estimate,
oscillatory decay, a signed arithmetic bound, or RH.
