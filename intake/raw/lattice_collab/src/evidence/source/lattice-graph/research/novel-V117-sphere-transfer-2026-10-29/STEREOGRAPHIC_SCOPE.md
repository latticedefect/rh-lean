# V117 exact stereographic bridge

`StereographicPolynomial.lean` and `ActualStereographic.lean` both compile at the unchanged default Lean limits. Their saved logs are `stereo_check.log` and `actual_stereo_check.log`; all 15 displayed axiom audits use only `propext`, `Classical.choice`, and `Quot.sound`. Root owns the independent fresh build and final manifest. No prior validated file was changed.

The chart uses the existing `ClockEuclidean = EuclideanSpace ℝ (Fin 8)` and `ClockSphere`, not a new model sphere. For `w : Fin 7 → ℝ`, set

    r² = Σ_j w_j²,  D = 1+r²,
    y_s(w) = s · (1−r², 2w_0, ..., 2w_6) / D.

For `s²=1`, `stereoPoint_mem_sphere` proves this is on the actual sphere. The sign multiplies **all eight** coordinates. This convention matters for the inverse: on the closed hemisphere `s*y_0≥0`,

    w_j = s*y_(j+1)/(1+s*y_0).

`stereoPoint_inverse` proves the exact inverse identity. `stereoInverse_radiusSq_le_one` gives `Σw_j²≤1`; `stereoInverse_coordinate_le_one` gives every `|w_j|≤1`. `stereoSphere_covered_by_two_hemispheres` covers every point of the actual sphere by the `s=1` or `s=−1` chart with `r²≤1`.

For a real homogeneous degree-d polynomial `P` in eight variables, `stereoNumerator P s` substitutes the polynomial vector

    (s(1−ΣX_j²), 2sX_0, ..., 2sX_6).

The two principal declarations are:

- `stereoNumerator_eval`: evaluation of this numerator equals `D^d` times evaluation of `P` at the actual chart coordinates. No denominator is discarded, and `stereoDenominator_pos` proves it is positive everywhere.
- `stereoNumerator_totalDegree`: the numerator has total degree at most `2*d`. The proof is coefficientwise and uses the homogeneous support degrees; it is not a sampled symbolic check.

`stereoNumerator_eval_sphere` states the same identity through the actual `ClockSphere` subtype. `stereoNumerator_degree_fifteen` gives degree at most 30, and `homogeneous_eval_neg_fifteen` proves oddness of every homogeneous degree-15 polynomial.

The separate consumer `ActualStereographic.lean` imports both this generic chart algebra and `MetricPolynomialSeparation`. It defines `clockCrossGradientStereoNumerator` from the actual orthonormal cross-gradient and proves:

- `clockCrossGradientStereoNumerator_totalDegree`: degree at most 30 for each actual component.
- `clockCrossGradientStereoNumerator_eval` and `_eval_sphere`: the numerator evaluates to `D^15` times that component of the actual Euclidean vector.
- `clockProfileStereoNumerator_eval_sphere`: for every positive complete-shell element, its degree-8 profile numerator evaluates to `D^8` times the existing physical-rotation `sphereRotationProfile`.

The generic module is independent of the metric module; the consumer imports both, so the dependency graph is acyclic.

These statements do **not** prove a coefficient lower bound for the chart numerator, a uniform bound comparing its coefficients with the original polynomial, chart Jacobian/density bounds for `sphereMeasure`, or a sphere sublevel estimate. They also do not identify the logarithmic phase's differential with its sphere gradient or perform the nonstationary-phase integration by parts. The existing box sublevel theorem therefore still has unfilled geometric hypotheses before it can imply the intended sphere estimate. No uniform overlap, gate, or RH conclusion is asserted here.
