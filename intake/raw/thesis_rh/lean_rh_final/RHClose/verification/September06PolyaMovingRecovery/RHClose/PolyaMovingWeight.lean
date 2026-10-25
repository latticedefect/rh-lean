import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compact moving weights on the positive half-line

This file packages the moving test function used in the finite Abel estimate.
For a profile `F` supported in `[-R, R]`, the function

`x ↦ exp (-log x / 2) * F (w - log x)`

is extended by zero to the nonpositive half-line.  Its support remains a
positive compact interval, so this extension is globally `C¹` despite the
logarithm at the origin.
-/

namespace RHClose.PolyaMovingWeight

open Filter
open scoped Topology

/-- The compact moving weight, extended by zero off the positive half-line. -/
noncomputable def movingWeight (w : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-Real.log x / 2) * F (w - Real.log x) else 0

/-- The defining formula on the positive half-line. -/
theorem movingWeight_of_pos (w : ℝ) (F : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    movingWeight w F x =
      Real.exp (-Real.log x / 2) * F (w - Real.log x) := by
  simp [movingWeight, hx]

/-- The moving weight is zero on the nonpositive half-line. -/
theorem movingWeight_of_nonpos (w : ℝ) (F : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    movingWeight w F x = 0 := by
  simp [movingWeight, not_lt.mpr hx]

private theorem value_eq_zero_of_not_mem_support
    {F : ℝ → ℝ} {v R : ℝ}
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    (hv : v ∉ Set.Icc (-R) R) :
    F v = 0 := by
  by_contra hne
  exact hv (hFsupp hne)

/-- Below the lower exponential endpoint the moving weight vanishes. -/
theorem movingWeight_eq_zero_of_lt_lower
    (w R : ℝ) (F : ℝ → ℝ)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    {x : ℝ} (hx : x < Real.exp (w - R)) :
    movingWeight w F x = 0 := by
  by_cases hx0 : 0 < x
  · rw [movingWeight_of_pos w F hx0]
    have hlog : Real.log x < w - R :=
      (Real.log_lt_iff_lt_exp hx0).2 hx
    have hout : w - Real.log x ∉ Set.Icc (-R) R := by
      simp only [Set.mem_Icc, not_and_or]
      right
      linarith
    rw [value_eq_zero_of_not_mem_support hFsupp hout, mul_zero]
  · exact movingWeight_of_nonpos w F (not_lt.mp hx0)

/-- Above the upper exponential endpoint the moving weight vanishes. -/
theorem movingWeight_eq_zero_of_upper_lt
    (w R : ℝ) (F : ℝ → ℝ)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R)
    {x : ℝ} (hx : Real.exp (w + R) < x) :
    movingWeight w F x = 0 := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  rw [movingWeight_of_pos w F hx0]
  have hlog : w + R < Real.log x :=
    (Real.lt_log_iff_exp_lt hx0).2 hx
  have hout : w - Real.log x ∉ Set.Icc (-R) R := by
    simp only [Set.mem_Icc, not_and_or]
    left
    linarith
  rw [value_eq_zero_of_not_mem_support hFsupp hout, mul_zero]

/-- The support of the moving weight lies in the expected positive compact
interval. -/
theorem movingWeight_support_subset
    (w R : ℝ) (F : ℝ → ℝ)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R) :
    Function.support (movingWeight w F) ⊆
      Set.Icc (Real.exp (w - R)) (Real.exp (w + R)) := by
  intro x hx
  constructor
  · by_contra hnot
    have hlt : x < Real.exp (w - R) := lt_of_not_ge hnot
    exact hx (movingWeight_eq_zero_of_lt_lower w R F hFsupp hlt)
  · by_contra hnot
    have hlt : Real.exp (w + R) < x := lt_of_not_ge hnot
    exact hx (movingWeight_eq_zero_of_upper_lt w R F hFsupp hlt)

/-- The value at the lower support endpoint.  Notice that this endpoint
corresponds to the profile value at `R`. -/
theorem movingWeight_lower_endpoint
    (w R : ℝ) (F : ℝ → ℝ) (hFR : F R = 0) :
    movingWeight w F (Real.exp (w - R)) = 0 := by
  rw [movingWeight_of_pos w F (Real.exp_pos _), Real.log_exp]
  have harg : w - (w - R) = R := by ring
  rw [harg, hFR, mul_zero]

/-- The value at the upper support endpoint.  This endpoint corresponds to
the profile value at `-R`. -/
theorem movingWeight_upper_endpoint
    (w R : ℝ) (F : ℝ → ℝ) (hFnegR : F (-R) = 0) :
    movingWeight w F (Real.exp (w + R)) = 0 := by
  rw [movingWeight_of_pos w F (Real.exp_pos _), Real.log_exp]
  have harg : w - (w + R) = -R := by ring
  rw [harg, hFnegR, mul_zero]

/-- The derivative of the moving weight at a positive point. -/
theorem hasDerivAt_movingWeight_of_pos
    (w : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (movingWeight w F)
      (-(Real.exp (-Real.log x / 2) / x) *
        (F (w - Real.log x) / 2 + deriv F (w - Real.log x))) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hneglog : HasDerivAt (fun y : ℝ => -Real.log y / 2) (-x⁻¹ / 2) x :=
    hlog.neg.div_const 2
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-Real.log y / 2))
      (Real.exp (-Real.log x / 2) * (-x⁻¹ / 2)) x :=
    Real.hasDerivAt_exp _ |>.comp x hneglog
  have harg : HasDerivAt (fun y : ℝ => w - Real.log y) (-x⁻¹) x :=
    by simpa only [Pi.sub_apply, zero_sub] using (hasDerivAt_const x w).sub hlog
  have hcomp : HasDerivAt (fun y : ℝ => F (w - Real.log y))
      (deriv F (w - Real.log x) * (-x⁻¹)) x :=
    (hF.differentiable_one (w - Real.log x)).hasDerivAt.comp x harg
  have hprod := hexp.mul hcomp
  have heq :
      movingWeight w F =ᶠ[𝓝 x]
        (fun y : ℝ => Real.exp (-Real.log y / 2) * F (w - Real.log y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : 0 < y := hy
    simp [movingWeight, hy']
  convert hprod.congr_of_eventuallyEq heq using 1
  field_simp [hx.ne']
  ring

/-- The explicit derivative formula on the positive half-line. -/
theorem deriv_movingWeight_of_pos
    (w : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    {x : ℝ} (hx : 0 < x) :
    deriv (movingWeight w F) x =
      -(Real.exp (-Real.log x / 2) / x) *
        (F (w - Real.log x) / 2 + deriv F (w - Real.log x)) :=
  (hasDerivAt_movingWeight_of_pos w hF hx).deriv

/-- The zero extension is globally `C¹`: compact support of the profile makes
it locally zero around the logarithmic singularity at the origin. -/
theorem movingWeight_contDiff_one
    (w R : ℝ) {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R) :
    ContDiff ℝ 1 (movingWeight w F) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hlog : ContDiffAt ℝ 1 Real.log x := Real.contDiffAt_log.2 hx.ne'
    have hbranch : ContDiffAt ℝ 1
        (fun y : ℝ => Real.exp (-Real.log y / 2) * F (w - Real.log y)) x :=
      (hlog.neg.div_const 2).exp.mul
        (hF.contDiffAt.comp x (contDiffAt_const.sub hlog))
    apply hbranch.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : 0 < y := hy
    simp [movingWeight, hy']
  · have hlower : 0 < Real.exp (w - R) := Real.exp_pos _
    have hxlower : x < Real.exp (w - R) :=
      lt_of_le_of_lt (not_lt.mp hx) hlower
    have hzero : movingWeight w F =ᶠ[𝓝 x] (fun _ : ℝ => 0) := by
      filter_upwards [Iio_mem_nhds hxlower] with y hy
      exact movingWeight_eq_zero_of_lt_lower w R F hFsupp hy
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- The moving weight has compact support. -/
theorem movingWeight_hasCompactSupport
    (w R : ℝ) (F : ℝ → ℝ)
    (hFsupp : Function.support F ⊆ Set.Icc (-R) R) :
    HasCompactSupport (movingWeight w F) := by
  refine HasCompactSupport.intro
    (isCompact_Icc (a := Real.exp (w - R)) (b := Real.exp (w + R))) ?_
  intro x hx
  by_contra hne
  exact hx (movingWeight_support_subset w R F hFsupp hne)

#print axioms movingWeight
#print axioms movingWeight_of_pos
#print axioms movingWeight_of_nonpos
#print axioms movingWeight_eq_zero_of_lt_lower
#print axioms movingWeight_eq_zero_of_upper_lt
#print axioms movingWeight_support_subset
#print axioms movingWeight_lower_endpoint
#print axioms movingWeight_upper_endpoint
#print axioms hasDerivAt_movingWeight_of_pos
#print axioms deriv_movingWeight_of_pos
#print axioms movingWeight_contDiff_one
#print axioms movingWeight_hasCompactSupport

end RHClose.PolyaMovingWeight
