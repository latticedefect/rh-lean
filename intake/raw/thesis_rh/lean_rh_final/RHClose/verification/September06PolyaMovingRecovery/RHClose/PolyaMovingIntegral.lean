import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic substitution for compact moving weights

This module isolates the continuous change of variables `v = w - log x` on
a finite positive interval.  It is independent of the global extension used
later in Abel summation.
-/

namespace RHClose.PolyaMovingIntegral

open MeasureTheory Set
open scoped Interval

/-- Generic logarithmic moving-weight substitution on a symmetric compact
interval.  The set integrals use `(a,b]`; endpoints are immaterial for
Lebesgue measure but are kept consistent with finite Abel summation. -/
theorem movingLogIntegral_eq {R w : ℝ} (hR : 0 ≤ R) {G : ℝ → ℝ}
    (hG : Continuous G) :
    Real.exp (-w / 2) *
        (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
          Real.exp (-Real.log x / 2) * G (w - Real.log x)) =
      ∫ v in Set.Ioc (-R) R, Real.exp (-v / 2) * G v := by
  let φ : ℝ → ℝ := fun v => Real.exp (w - v)
  let φ' : ℝ → ℝ := fun v => -Real.exp (w - v)
  let g : ℝ → ℝ := fun x =>
    Real.exp (-w / 2) * (Real.exp (-Real.log x / 2) * G (w - Real.log x))
  have hφ : ∀ v ∈ Set.uIcc (-R) R, HasDerivAt φ (φ' v) v := by
    intro v _
    dsimp [φ, φ']
    convert (Real.hasDerivAt_exp (w - v)).comp v
      ((hasDerivAt_const v w).sub (hasDerivAt_id v)) using 1
    all_goals ring
  have hφ' : ContinuousOn φ' (Set.uIcc (-R) R) := by
    dsimp [φ']
    fun_prop
  have hg : ContinuousOn g (φ '' [[(-R), R]]) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hpos : 0 < φ v := Real.exp_pos _
    have hlog : ContinuousAt Real.log (φ v) := Real.continuousAt_log hpos.ne'
    dsimp [g]
    exact (continuousAt_const.mul
      ((Real.continuous_exp.continuousAt.comp
        ((hlog.neg.div_const 2))).mul
        (hG.continuousAt.comp (continuousAt_const.sub hlog)))).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := -R) (b := R) hφ hφ' hg
  have horder : Real.exp (w - R) ≤ Real.exp (w + R) := by
    apply Real.exp_le_exp.mpr
    linarith
  rw [← intervalIntegral.integral_of_le horder,
    ← intervalIntegral.integral_of_le (neg_le_self hR)]
  have hφlo : φ (-R) = Real.exp (w + R) := by
    dsimp [φ]
    congr 1
    ring
  have hφhi : φ R = Real.exp (w - R) := rfl
  rw [hφlo, hφhi] at hsub
  rw [← intervalIntegral.integral_const_mul]
  change (∫ x in Real.exp (w - R)..Real.exp (w + R), g x) =
    ∫ v in -R..R, Real.exp (-v / 2) * G v
  have hsub' : (∫ x in Real.exp (w - R)..Real.exp (w + R), g x) =
      -(∫ v in -R..R, (g ∘ φ) v * φ' v) := by
    calc
      (∫ x in Real.exp (w - R)..Real.exp (w + R), g x) =
          -(∫ x in Real.exp (w + R)..Real.exp (w - R), g x) := by
            rw [intervalIntegral.integral_symm]
      _ = -(∫ v in -R..R, (g ∘ φ) v * φ' v) := by rw [← hsub]
  rw [hsub']
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp [g, φ, φ']
  rw [Real.log_exp]
  have harg : w - (w - v) = v := by ring
  rw [harg]
  have hexp : Real.exp (-(w - v) / 2) * Real.exp (w - v) =
      Real.exp ((w - v) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp' : Real.exp (-w / 2) * Real.exp ((w - v) / 2) =
      Real.exp (-v / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    -(Real.exp (-w / 2) * (Real.exp (-(w - v) / 2) * G v) *
        -Real.exp (w - v)) =
        (Real.exp (-w / 2) *
          (Real.exp (-(w - v) / 2) * Real.exp (w - v))) * G v := by ring
    _ = Real.exp (-v / 2) * G v := by rw [hexp, hexp']

/-- The moving substitution for the pole-moment integrand. -/
theorem movingPoleIntegral_eq {R w : ℝ} (hR : 0 ≤ R) {F : ℝ → ℝ}
    (hF : Continuous F) :
    Real.exp (-w / 2) *
        (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
          Real.exp (-Real.log x / 2) * F (w - Real.log x)) =
      ∫ v in Set.Ioc (-R) R, Real.exp (-v / 2) * F v :=
  movingLogIntegral_eq hR hF

/-- The same substitution for the absolute derivative weight used in the
quantitative Abel error bound. -/
theorem movingDerivativeWeightIntegral_eq {R w : ℝ} (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) :
    Real.exp (-w / 2) *
        (∫ x in Set.Ioc (Real.exp (w - R)) (Real.exp (w + R)),
          Real.exp (-Real.log x / 2) *
            |F (w - Real.log x) / 2 + deriv F (w - Real.log x)|) =
      ∫ v in Set.Ioc (-R) R,
        Real.exp (-v / 2) * |F v / 2 + deriv F v| := by
  exact movingLogIntegral_eq (w := w) hR
    ((hF.continuous.div_const 2).add hF.continuous_deriv_one |>.abs)

#print axioms movingLogIntegral_eq
#print axioms movingPoleIntegral_eq
#print axioms movingDerivativeWeightIntegral_eq

end RHClose.PolyaMovingIntegral
