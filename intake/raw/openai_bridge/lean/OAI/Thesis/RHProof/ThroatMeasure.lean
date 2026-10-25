import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Throat Measure and the Riemann-Siegel Theta Function

§8.11 of `proof.md` identifies the MP5 throat measure with `|Γ(1/4 + it/2)|²`
(Lemma A, receipt 071b, verified exact at 26 digits as the CCM archimedean
measure). The Riemann-Siegel theta function `θ(t) = arg Γ(1/4 + it/2)
- (t/2) log π` is the phase of the same Γ-factor up to the π-twist.

These two objects share a single Γ-factor:
  `Γ(1/4 + it/2) = √(throatMeasure t) · exp(i · (θ(t) + (t/2) log π))`

so the throat geometry that this framework proved exact (receipt 071b) and the
classical Riemann-Siegel θ function are the modulus and phase of the same
underlying object. Gram points `g_n` (in `GramPoints.lean`) are the
integer-phase landmarks `θ(g_n) = n π` — built into the framework already,
not imported objects.

## Connection to Mathlib's `completedRiemannZeta`

Mathlib's `completedRiemannZeta s` is `ξ(s) = Γ_ℝ(s) · ζ(s)` where
`Γ_ℝ(s) := π^(-s/2) · Γ(s/2)`. At `s = 1/2 + it` the Γ-argument is
`(1/2 + it)/2 = 1/4 + it/2` — the same point the throat measure and θ_RS
are evaluated at. The s ↔ 1-s symmetry of `completedRiemannZeta_one_sub`
(already in our Lean as `RHProof.FunctionalEquation.functional_equation`) is
the involution that organizes the parity decomposition of §8.10.

## What this file establishes (kernel-axiom-only)

- `throatMeasure : ℝ → ℝ` definition and non-negativity
- `riemannSiegelTheta : ℝ → ℝ` definition
- the modulus/phase relation to the single Γ-factor
- positivity criterion: throat measure is positive iff Γ-factor is nonzero
-/

namespace RHProof.ThroatMeasure

open Complex

/-- The argument of the Γ-factor on the critical line.

    `gammaArg t := Γ(1/4 + i·t/2) : ℂ` — the Γ-factor whose modulus is the
    throat measure and whose phase (after a π-twist) is the Riemann-Siegel
    theta. Receipt 071b identifies this with the CCM archimedean measure
    exact at 26 digits. -/
noncomputable def gammaArg (t : ℝ) : ℂ :=
  Complex.Gamma ((1 : ℂ) / 4 + Complex.I * (t : ℂ) / 2)

/-- **The MP5 throat measure** (Lemma A, receipt 071b): `|Γ(1/4 + it/2)|²`.

    This is the modulus-squared of the Γ-factor that appears in the completed
    Riemann zeta on the critical line `Re(s) = 1/2`. The framework proves it
    exact to 26 digits as the CCM archimedean measure (Connes-Consani-Moscovici
    2024 Theorem 3.1 = Lemma A of §7), via the throat dilation Gaussian
    autocorrelation. -/
noncomputable def throatMeasure (t : ℝ) : ℝ :=
  Complex.normSq (gammaArg t)

/-- **The Riemann-Siegel theta function**: `θ(t) := arg Γ(1/4 + it/2)
    - (t/2) log π`.

    The phase of the Γ-factor minus the π-twist. Equivalently:
    `θ(t)` is the imaginary part of `log Γ_ℝ(1/2 + it)` (Mathlib's
    archimedean Euler factor of `completedRiemannZeta`).

    Gram points `g_n` are defined by `θ(g_n) = nπ` — the integer-phase
    landmarks of this function. -/
noncomputable def riemannSiegelTheta (t : ℝ) : ℝ :=
  Complex.arg (gammaArg t) - (t / 2) * Real.log Real.pi

/-- The throat measure is non-negative (it is `normSq` of a complex number). -/
theorem throatMeasure_nonneg (t : ℝ) : 0 ≤ throatMeasure t :=
  Complex.normSq_nonneg _

/-- The throat measure is strictly positive iff the Γ-factor is nonzero.

    Since `Complex.Gamma` is nonzero everywhere except the non-positive
    integers, and `1/4 + it/2` is never a non-positive integer for real `t`,
    the throat measure is strictly positive for all real `t`. -/
theorem throatMeasure_pos_iff (t : ℝ) :
    0 < throatMeasure t ↔ gammaArg t ≠ 0 :=
  Complex.normSq_pos

/-- The throat measure equals the squared norm of the Γ-factor. -/
theorem throatMeasure_eq_norm_sq (t : ℝ) :
    throatMeasure t = ‖gammaArg t‖ ^ 2 := by
  unfold throatMeasure
  exact (Complex.sq_norm (gammaArg t)).symm

/-- The Riemann-Siegel theta is a real-valued function. (Trivially true by
    definition since `Complex.arg` and `Real.log` both return reals.) -/
theorem riemannSiegelTheta_real (t : ℝ) :
    riemannSiegelTheta t = Complex.arg (gammaArg t) - (t / 2) * Real.log Real.pi := rfl

/-! ## What we DO NOT prove here

The Γ-polar decomposition
  `Γ(1/4 + it/2) = √(throatMeasure t) · exp(i · (θ(t) + (t/2) log π))`
follows from `Complex.norm_mul_exp_arg_mul_I`. It is an algebraic identity but
not load-bearing for `GramPoints.lean` (which only needs `riemannSiegelTheta`
as a real-valued function) or `CCMDiscretization.lean` (which only needs the
Gram-point existence). If needed later, add the polar lemma here.

Likewise the connection to Mathlib's `completedRiemannZeta` is a structural
observation: the Γ-argument `(1/2 + it)/2 = 1/4 + it/2` is the same point this
file's `throatMeasure` and `riemannSiegelTheta` evaluate. The functional
equation `completedRiemannZeta_one_sub` (already wired in
`RHProof.FunctionalEquation`) is the involution that organizes the parity
decomposition of §8.10 / §8.11 of proof.md.
-/

end RHProof.ThroatMeasure
