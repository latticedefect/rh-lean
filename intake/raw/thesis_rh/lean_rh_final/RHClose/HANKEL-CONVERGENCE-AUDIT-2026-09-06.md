# Raw Hankel convergence audit

The candidate in `HankelTower.rh_of_hankel_converges` asks for scalar multiples
of raw characteristic polynomials, evaluated at the same complex variable, to
converge locally uniformly to `Xi_line`. The earlier bounded-spectrum objection
does not apply: `HankelGrowth` proves that the eigenvalues are unbounded.

The generic obstruction and the actual Hankel/Xi specialization have passed
their selected Lean builds and declaration-level axiom audits, using only
`propext`, `Classical.choice`, and `Quot.sound`. The driver independently called
MCP `lean_verify` on `HankelConvergenceObstruction.no_hankel_convergence`: the
tool returned the same standard trio, no warnings, and `isError: false`.

Thus the exact convergence premise of `HankelTower.rh_of_hankel_converges` is
impossible for every complex scalar sequence. That old implication remains
logically valid, but this candidate cannot supply its premise. This does not
prove or disprove RH.

For a monic polynomial with roots `r_j >= 0`,

    |p(-t)| = product_j (t + r_j),  t >= 0.

Consequently `|c*p(0)| <= |c*p(-t)|` for every complex scalar `c`. Pointwise
convergence preserves this inequality. If the limit `f` satisfies `f(0) != 0`
and `f(-t) -> 0`, the inequality is impossible. There is no bounded-spectrum or
degree-growth hypothesis in this argument, and roots at zero cause no exception.

The checked application uses these declarations:

* `PhiPositivity.hankel_posSemidef_unconditional`, together with Mathlib
  `Matrix.IsHermitian.charpoly_eq` and `Matrix.PosSemidef.eigenvalues_nonneg`,
  gives the nonnegative roots.
* `DeBruijnNewman.H_zero_eq_XiLine polyaTransform_holds` and
  `RealRootedClosed.H_apply_zero_pos 0` give `Xi_line 0 != 0`.
* `XiFourierDecay.Xi_line_real_eq_fourier` now proves, from
  `polyaTransform_holds`, the actual `mellinWindow` definition, and Mathlib's
  real Fourier formula with its `2*pi` convention,

      Xi_line(t) = 2 * Fourier(Phi)(-t/(2*pi)).

  The selected module build and standard-trio axiom audit passed; the driver
  inspected `verification/September06XiFourierDecay.out`. The same module now
  proves `Xi_line_neg_real_tendsto_zero` using Mathlib
  `Real.zero_at_infty_fourier`, and `Xi_line_zero_ne_zero`. All three public
  theorems have standard-trio axiom audits; the checker also reports a clean
  MCP verification of the decay theorem. `HankelConvergenceObstruction` then
  proves the nonnegative-root property and `no_hankel_convergence`, whose only
  parameter is the complex scalar sequence `c`.

The GPT-5.6-Luna checker validated the generic polynomial obstruction in
`NonnegativeSpectrumObstruction.lean`; the driver reviewed all three axiom outputs
in `verification/September06NonnegativeSpectrum.out`. MCP `lean_verify` returned
an inconclusive missing-axiom-output result, so the accepted evidence is the
successful direct Lean build and audit. The checker also completed the
specialization; its two declarations are audited in
`verification/September06HankelConvergence.out`. The driver's final successful
MCP result is saved in `verification/September06HankelConvergence.mcp.json`.
The driver retained the derivation and reviewed each exact statement.
No new theorem here establishes RH.

Scope: this argument concerns the raw PSD characteristic-polynomial candidate.
It does not exclude shifted spectra, symmetric positive/negative spectra,
different spectral parameters, or other constructions.
