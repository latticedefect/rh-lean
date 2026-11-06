/-
Backport for the Mathlib pin 0df444a (Lean v4.33.1): the Mathlib used by Sphere-Packing-Lean has
`Derivative.isZeroAtImInfty_normalizedDerivOfComplex` (a holomorphic function bounded at `i∞` has
normalised derivative `D F → 0` at `i∞`); this pin's `Mathlib.NumberTheory.ModularForms.Derivative`
does not. Proved here by the Cauchy estimate on the disc of radius `Im z / 2`.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Analysis.Complex.Liouville

open UpperHalfPlane hiding I
open Real Complex Metric
open scoped Manifold Topology

namespace Derivative

@[expose] public section

/-- A holomorphic function bounded at `i∞` has normalised derivative tending to `0` at `i∞`
(Cauchy estimate: `‖deriv F z‖ ≤ M / (Im z / 2)`). -/
theorem isZeroAtImInfty_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hb : IsBoundedAtImInfty F) : IsZeroAtImInfty (D F) := by
  obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  have hdiff : DifferentiableOn ℂ (F ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hF
  set K : ℝ := ‖((2 * π * I : ℂ))⁻¹‖ * (2 * |M|) with hK
  refine ⟨max (2 * A) (K / ε + 1), fun z hz => ?_⟩
  have hzA : 2 * A ≤ z.im := le_trans (le_max_left _ _) hz
  have hzK : K / ε + 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := z.im_pos
  have hr : 0 < z.im / 2 := by positivity
  have hcb : closedBall (z : ℂ) (z.im / 2) ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    have h1 : |w.im - (z : ℂ).im| ≤ ‖w - z‖ := by
      simpa using Complex.abs_im_le_norm (w - z)
    have h2 : ‖w - z‖ ≤ z.im / 2 := by
      simpa [dist_eq_norm] using mem_closedBall.mp hw
    have h3 := (abs_le.mp (h1.trans h2)).1
    simp only [UpperHalfPlane.coe_im] at h3
    show 0 < w.im
    linarith
  have hcont : DiffContOnCl ℂ (F ∘ ofComplex) (ball (z : ℂ) (z.im / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hdiff.mono hcb
  have hsph : ∀ w ∈ sphere (z : ℂ) (z.im / 2), ‖(F ∘ ofComplex) w‖ ≤ M := by
    intro w hw
    have hw' : w ∈ closedBall (z : ℂ) (z.im / 2) := sphere_subset_closedBall hw
    have hwpos : 0 < w.im := hcb hw'
    have h1 : |w.im - (z : ℂ).im| ≤ ‖w - z‖ := by
      simpa using Complex.abs_im_le_norm (w - z)
    have h2 : ‖w - z‖ = z.im / 2 := by
      simpa [dist_eq_norm] using mem_sphere.mp hw
    have h3 := (abs_le.mp (h1.trans h2.le)).1
    simp only [UpperHalfPlane.coe_im] at h3
    have hAw : A ≤ (⟨w, hwpos⟩ : ℍ).im := by
      show A ≤ w.im
      linarith
    have := hMA ⟨w, hwpos⟩ hAw
    simpa [Function.comp_apply, ofComplex_apply_of_im_pos hwpos] using this
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hcont hsph
  have hM_le : M / (z.im / 2) ≤ 2 * |M| / z.im := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [le_abs_self M]) hzpos.le
  have hDz : ‖D F z‖ = ‖((2 * π * I : ℂ))⁻¹‖ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := by
    simp [normalizedDerivOfComplex]
  have hKz : K / z.im ≤ ε := by
    rw [div_le_iff₀ hzpos]
    have : K / ε ≤ z.im := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  calc ‖D F z‖ = ‖((2 * π * I : ℂ))⁻¹‖ * ‖deriv (F ∘ ofComplex) (z : ℂ)‖ := hDz
    _ ≤ ‖((2 * π * I : ℂ))⁻¹‖ * (2 * |M| / z.im) :=
        mul_le_mul_of_nonneg_left (hderiv.trans hM_le) (norm_nonneg _)
    _ = K / z.im := by rw [hK]; ring
    _ ≤ ε := hKz

end

end Derivative
