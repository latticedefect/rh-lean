# Actual sphere/chart measure comparison

`SphereChartMeasure.lean` proves `sphereMeasure_chart_comparison`: there is a
fixed finite nonnegative constant C such that, for every measurable set A on
the existing `ClockSphere`, its existing probability measure is at most C
times the sum of the ordinary seven-dimensional volumes of the two chart
preimages restricted to the cube `[-1,1]^7`.

The proof uses the original `sphereRawMeasure = volume.toSphere` definition.
For each hemisphere, its radial cone is included in the Euclidean image of
the actual stereographic cone map. The coordinate cone map is C1 everywhere
because its denominator is positive. On the fixed compact convex eight-cube
it therefore has a finite Lipschitz constant. Hausdorff measure equals ordinary
volume on `Fin 8 -> Real`; the Lipschitz image inequality bounds the cone
volume by a fixed constant times its domain volume. Splitting the first radial
coordinate with the measure-preserving product equivalence gives domain
volume exactly equal to the seven-dimensional chart volume, since the radial
interval is `(0,1)`. The conversion to `ClockEuclidean` preserves volume.

The two closed hemispheres cover every sphere set. Possible equator overlap
is handled by subadditivity. The final probability normalization uses the
actual finite nonzero raw sphere mass. No density, Jacobian estimate or
measure equivalence is an unproved premise. Constants depend on the fixed
charts and dimension, not on shell, pair, height or sublevel threshold.

This is an upper measure comparison, not an exact surface density formula.
It can be combined with the separate chart polynomial sublevel proof. It
does not identify a logarithmic phase differential or prove integration by
parts, oscillatory decay, signed cancellation or RH.
