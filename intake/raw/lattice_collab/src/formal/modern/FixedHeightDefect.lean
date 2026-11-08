import ActualGate

/-!
A fixed-height zero kernel becomes invisible on a polylogarithmic cutoff.
This is a statement about the explicit kernel below. It is not an explicit
formula for zeta and does not disprove an arithmetic implication to RH.
-/
namespace DesertTargetAudit
open Filter
open scoped Topology

/-- The tapered exponential kernel attached to a fixed horizontal displacement
`delta` and ordinate `gamma`, observed at height `t`. -/
noncomputable def fixedZeroKernel (delta gamma X t : ℝ) : ℂ :=
  (Complex.exp (((delta : ℂ) + Complex.I * (gamma-t)) * Real.log X)-1) /
    ((((delta : ℂ) + Complex.I * (gamma-t))^2) * Real.log X)

theorem fixedZeroKernel_norm_le (delta gamma X t : ℝ)
    (hX : 2 ≤ X) (hd : delta ≤ 1) (ht : 2*|gamma|+1 ≤ t) :
    ‖fixedZeroKernel delta gamma X t‖ ≤ (4/Real.log 2)*(X+1)/t^2 := by
  have hX0 : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogle : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have ht0 : 0 < t := by linarith [abs_nonneg gamma]
  have hgt : t/2 ≤ t-gamma := by linarith [le_abs_self gamma]
  let z : ℂ := (delta : ℂ)+Complex.I*(gamma-t)
  have hzsq : ‖z‖^2 = delta^2+(gamma-t)^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [z, Complex.normSq_apply]
    ring
  have hzlower : t^2/4 ≤ ‖z‖^2 := by
    rw [hzsq]
    nlinarith [sq_nonneg delta, sq_nonneg (t/2), sq_nonneg (t-gamma-t/2)]
  have hzpos : 0 < ‖z‖^2 := lt_of_lt_of_le (by positivity) hzlower
  have hden : 0 < ‖z‖^2*Real.log X := mul_pos hzpos hlog
  have hexp : ‖Complex.exp (z*Real.log X)‖ ≤ X := by
    rw [Complex.norm_exp]
    have hre : (z*(Real.log X : ℂ)).re = delta*Real.log X := by simp [z]
    rw [hre]
    calc
      Real.exp (delta*Real.log X) ≤ Real.exp (Real.log X) :=
        Real.exp_le_exp.mpr (by nlinarith)
      _ = X := Real.exp_log hX0
  have hnum : ‖Complex.exp (z*Real.log X)-1‖ ≤ X+1 := by
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_right hexp 1)
  have hbound : ‖fixedZeroKernel delta gamma X t‖ ≤
      (X+1)/(‖z‖^2*Real.log X) := by
    unfold fixedZeroKernel
    change ‖(Complex.exp (z*Real.log X)-1)/(z^2*(Real.log X : ℂ))‖ ≤ _
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hlog]
    exact div_le_div_of_nonneg_right hnum hden.le
  have hdenlower : t^2/4*Real.log 2 ≤ ‖z‖^2*Real.log X :=
    mul_le_mul hzlower hlogle hlog2.le (sq_nonneg _)
  calc
    ‖fixedZeroKernel delta gamma X t‖ ≤ (X+1)/(‖z‖^2*Real.log X) := hbound
    _ ≤ (X+1)/(t^2/4*Real.log 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hdenlower
    _ = (4/Real.log 2)*(X+1)/t^2 := by ring

/-- The explicit uniform envelope in the polylogarithmic region. -/
noncomputable def fixedDefectEnvelope (A t : ℝ) : ℝ :=
  (4/Real.log 2)*((Real.log t)^A+1)/t^2

theorem fixedZeroKernel_polylog_bound (delta gamma A X t : ℝ)
    (hX : 2 ≤ X) (hd : delta ≤ 1) (ht : 2*|gamma|+1 ≤ t)
    (hcut : X ≤ (Real.log t)^A) :
    ‖fixedZeroKernel delta gamma X t‖ ≤ fixedDefectEnvelope A t := by
  apply (fixedZeroKernel_norm_le delta gamma X t hX hd ht).trans
  unfold fixedDefectEnvelope
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith : X+1 ≤ (Real.log t)^A+1) (by positivity)

theorem fixedDefectEnvelope_tends_zero (A : ℝ) :
    Tendsto (fixedDefectEnvelope A) atTop (𝓝 0) := by
  have hA := DesertTransfer.polylog_envelope_tends_zero (4/Real.log 2) A 2 (by norm_num)
  have h0 := DesertTransfer.polylog_envelope_tends_zero (4/Real.log 2) 0 2 (by norm_num)
  have hsum := hA.add h0
  have hsum' : Tendsto (fun t : ℝ => (4/Real.log 2)*((Real.log t)^A/t^2) +
      (4/Real.log 2)*(1/t^2)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, Real.rpow_two, zero_add] using hsum
  convert hsum' using 1
  funext t
  simp only [fixedDefectEnvelope]
  ring

theorem fixedZeroKernel_uniform_small (delta gamma A : ℝ) (hd : delta ≤ 1)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ t in atTop, ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^A →
      ‖fixedZeroKernel delta gamma X t‖ < epsilon := by
  have he := (fixedDefectEnvelope_tends_zero A).eventually (gt_mem_nhds hepsilon)
  filter_upwards [he, eventually_ge_atTop (2*|gamma|+1)] with t ht htime
  intro X hX hcut
  exact lt_of_le_of_lt (fixedZeroKernel_polylog_bound delta gamma A X t hX hd htime hcut) ht

/-- A finite set of fixed kernels, with arbitrary fixed complex coefficients. -/
noncomputable def finiteZeroKernel {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (delta gamma : ι → ℝ) (X t : ℝ) : ℂ :=
  ∑ j ∈ S, c j * fixedZeroKernel (delta j) (gamma j) X t

theorem finiteZeroKernel_norm_le {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (delta gamma : ι → ℝ) (A X t : ℝ)
    (hd : ∀ j ∈ S, delta j ≤ 1) (hX : 2 ≤ X)
    (ht : ∀ j ∈ S, 2*|gamma j|+1 ≤ t) (hcut : X ≤ (Real.log t)^A) :
    ‖finiteZeroKernel S c delta gamma X t‖ ≤
      (∑ j ∈ S, ‖c j‖) * fixedDefectEnvelope A t := by
  unfold finiteZeroKernel
  calc
    _ ≤ ∑ j ∈ S, ‖c j*fixedZeroKernel (delta j) (gamma j) X t‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, ‖c j‖*fixedDefectEnvelope A t := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (fixedZeroKernel_polylog_bound _ _ _ _ _ hX (hd j hj) (ht j hj) hcut) (norm_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm

theorem finiteZeroKernel_uniform_small {ι : Type*} (S : Finset ι)
    (c : ι → ℂ) (delta gamma : ι → ℝ) (A : ℝ)
    (hd : ∀ j ∈ S, delta j ≤ 1) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∀ᶠ t in atTop, ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^A →
      ‖finiteZeroKernel S c delta gamma X t‖ < epsilon := by
  have he : Tendsto (fun t => (∑ j ∈ S, ‖c j‖)*fixedDefectEnvelope A t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (fixedDefectEnvelope_tends_zero A)
  have htime : ∀ᶠ t : ℝ in atTop, ∀ j ∈ S, 2*|gamma j|+1 ≤ t := by
    classical
    clear hd he
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      filter_upwards [eventually_ge_atTop (2*|gamma j|+1), ih] with t ht hS
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ht
      · exact hS k hk
  filter_upwards [he.eventually (gt_mem_nhds hepsilon), htime] with t ht hT
  intro X hX hcut
  exact lt_of_le_of_lt (finiteZeroKernel_norm_le S c delta gamma A X t hd hX hT hcut) ht

end DesertTargetAudit

#print axioms DesertTargetAudit.fixedZeroKernel_norm_le
#print axioms DesertTargetAudit.fixedZeroKernel_polylog_bound
#print axioms DesertTargetAudit.fixedDefectEnvelope_tends_zero
#print axioms DesertTargetAudit.fixedZeroKernel_uniform_small
#print axioms DesertTargetAudit.finiteZeroKernel_uniform_small
