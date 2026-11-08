# V118: completed actual sphere small-gradient estimate

The new modules `ChartSublevel.lean` and `SphereSublevel.lean` compile at the
unchanged default Lean limits against the frozen coefficient module and the
proved `SphereChartMeasure.lean`. Their saved local logs are
`chart_sublevel_check.log` and `sphere_sublevel_check.log`. The seven terminal
axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
The release's independent fresh build and complete manifest remain root-owned.

`DesertOctavian.actual_sphere_small_gradient` proves:

    ∃ C>0, ∀ n≥1, ∀ k,l∈shell(n), ¬clockCollision(k,l), ∀ ε>0,
      sphereMeasure.real {y : ClockSphere | ‖Forth_kl(y)‖≤ε}
        ≤ C * (n^8 * ε)^(1/3840).

The theorem is stronger than the requested `0<ε≤1` scope: it holds for all
positive ε. It uses the existing normalized probability sphere, actual
physical complete-shell profiles and the correct orthonormal degree15
cross-gradient. The constant is absolute, independent of n, k, l and ε.
No conditional comparison hypothesis remains in its statement or proof.

The chain is explicit:

- V118 coefficient control gives a fixed positive `c*n^(-8)` numerator
  coefficient for every actual noncollision on each signed chart.
- On the whole seven-cube, `1+sum w_j^2≤8`. The actual numerator identity and
  component norm bound give `|numerator_i(w)|≤8^15*ε` whenever the vector
  cross-gradient at that chart point has norm≤ε.
- V116's already proved degree30 seven-variable box theorem gives
  `actual_chart_sublevel`, with fixed positive constant
  `dimensionConstant 30 7 * (8^15/c)^(1/3840)`.
- The new proved actual sphere/chart measure comparison applies to the
  measurable small-gradient event. Its two chart preimages are exactly the
  sets bounded above. Their measures are finite because they lie in a compact
  cube; all ENNReal-to-real conversions supply this finiteness explicitly.
- Summing the two chart bounds and enlarging the fixed comparison constant
  proves the displayed probability-sphere inequality.

`continuous_orthonormalClockCrossGradientVector` and
`measurableSet_sphereGradientSublevel` use the actual polynomial evaluations,
so the event is measurable without a new premise. The bound includes points
where clock profiles vanish; the cross-gradient itself is polynomial and
well-defined everywhere.

This completes the previously open **polynomial small-gradient sphere
estimate**. The analytic identification with the logarithmic phase differential,
smooth cutoff extension across profile zero sets, divergence bounds,
integration by parts, pair-overlap decay and weighted polylogarithmic transfer
remain later links. A signed same-height arithmetic estimate and its exact
actual-zeta RH implication remain separate obligations.
