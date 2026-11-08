import PhaseCutoff
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Bounded

/-! Universal bounds for the unchanged scalar quotient in the actual escape field. -/
noncomputable section
open scoped ContDiff
namespace DesertOctavian.V192

/-- The actual totalized quotient vanishes throughout the closed inner interval. -/
theorem phaseScalarQuotient_zero {u : ℝ} (hu : |u| ≤ 1) :
    phaseScalarQuotient u = 0 := by
  simp [phaseScalarQuotient, phaseScalarCutoff_zero hu]

/-- One absolute bound holds on the entire real line, including zero and both tails. -/
theorem phaseScalarQuotient_abs_le_one (u : ℝ) : |phaseScalarQuotient u| ≤ 1 := by
  by_cases hu : |u| ≤ 1
  · simp [phaseScalarQuotient_zero hu]
  · have hu' : 1 < |u| := lt_of_not_ge hu
    have hc := phaseScalarCutoff_mem_Icc u
    rw [phaseScalarQuotient, abs_div, abs_of_nonneg hc.1]
    exact (div_le_one (lt_trans zero_lt_one hu')).mpr (hc.2.trans hu'.le)

/-- Differentiating the actual cutoff uses the unchanged globally smooth unit bump. -/
theorem phaseScalarCutoff_deriv (u : ℝ) :
    deriv phaseScalarCutoff u = -deriv (fun v : ℝ => phaseUnitBump v) u := by
  have hb : DifferentiableAt ℝ (fun v : ℝ => phaseUnitBump v) u :=
    (phaseUnitBump.contDiff : ContDiff ℝ ∞ (fun v : ℝ => phaseUnitBump v)).differentiable
      (by simp) u
  exact (hb.hasDerivAt.const_sub 1).deriv

/-- Compact support controls the bump derivative on all real inputs, not just a transition sample. -/
theorem phaseScalarCutoff_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |deriv phaseScalarCutoff u| ≤ C := by
  obtain ⟨C, hC⟩ := phaseUnitBump.hasCompactSupport.deriv.exists_bound_of_continuous
    ((phaseUnitBump.contDiff : ContDiff ℝ ∞ (fun v : ℝ => phaseUnitBump v)).continuous_deriv
      (by simp))
  refine ⟨max C 0, le_max_right _ _, fun u => ?_⟩
  rw [phaseScalarCutoff_deriv, abs_neg]
  have hu : |deriv (fun v : ℝ => phaseUnitBump v) u| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC u
  exact hu.trans (le_max_left _ _)

/-- The product identity differentiates everywhere, including the totalized point zero. -/
theorem phaseScalarQuotient_deriv_identity (u : ℝ) :
    deriv phaseScalarCutoff u =
      phaseScalarQuotient u + u * deriv phaseScalarQuotient u := by
  have hg : DifferentiableAt ℝ phaseScalarQuotient u :=
    phaseScalarQuotient_contDiff.differentiable (by simp) u
  have h : HasDerivAt (fun v : ℝ => v * phaseScalarQuotient v)
      (1 * phaseScalarQuotient u + u * deriv phaseScalarQuotient u) u :=
    (hasDerivAt_id u).mul hg.hasDerivAt
  have heq : (fun v : ℝ => v * phaseScalarQuotient v) = phaseScalarCutoff :=
    funext phaseScalarQuotient_mul
  simpa only [heq, one_mul] using h.deriv

/-- A single positive constant controls the weighted derivative on the full real line. -/
theorem phaseScalarQuotient_weighted_deriv_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |u * deriv phaseScalarQuotient u| ≤ B := by
  obtain ⟨C, hC, hbound⟩ := phaseScalarCutoff_deriv_bounded
  refine ⟨C + 1, by linarith, fun u => ?_⟩
  have hid := phaseScalarQuotient_deriv_identity u
  have heq : u * deriv phaseScalarQuotient u =
      deriv phaseScalarCutoff u - phaseScalarQuotient u := by linarith
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add (hbound u) (phaseScalarQuotient_abs_le_one u))

/-- Both constants precede the universal real input; the quotient constant can be exactly one. -/
theorem phaseScalarQuotient_uniform_bounds :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ,
      |phaseScalarQuotient u| ≤ A ∧ |u * deriv phaseScalarQuotient u| ≤ B := by
  obtain ⟨B, hB, hbound⟩ := phaseScalarQuotient_weighted_deriv_bounded
  exact ⟨1, zero_lt_one, B, hB, fun u => ⟨phaseScalarQuotient_abs_le_one u, hbound u⟩⟩

/-- The requested nonnegative-domain endpoint follows with the same universal constants. -/
theorem phaseScalarQuotient_uniform_bounds_nonneg :
    ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, 0 ≤ u →
      |phaseScalarQuotient u| ≤ A ∧ |u * deriv phaseScalarQuotient u| ≤ B := by
  obtain ⟨A, hA, B, hB, hbound⟩ := phaseScalarQuotient_uniform_bounds
  exact ⟨A, hA, B, hB, fun u _ => hbound u⟩

end DesertOctavian.V192
