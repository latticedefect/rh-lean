-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm): the module laid out at Gate A as Plans.Nov12.LevelTwoForm, minus the
-- declarations frozen in ['Def_U63_LevelTwoForm'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov12.Fourier
import Definitions.Def_U63_Fourier
import Definitions.Def_U63_LevelTwoForm

-- rh-lean's own. Builds on `Fourier` (this folder) and the intake module `Prop41`.
/-!
# The door's form at level 2 is diagonal in the Fourier basis of period `2 log 2`

At `x = 2` the prime comb of `qWeil 2` vanishes on every truncation (`Λ(1) = 0`, and `Φ(log 2) = 0` since the window is
`[0, log 2]`), so `v·Q_N v = archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ`, `L = log 2` (`form_two`). With `Φ` the cosine series of
`hasSum_phiV`, the archimedean part is `c_L Φ(0)` plus the Lévy energy `½ Σ_k 4L ‖f̂_k‖² W_k`, `W_k = ∫₀ᴸ w(y)(1 − cos(πky/L))`,
and the pole part is `Σ_k 4L ‖f̂_k‖² p_k`, `p_k = ∫₀ᴸ 2cosh(y/2) cos(πky/L)` (`hasSum_pole`). So any lower bounds `c₀ ≤ c_L`,
`ω_k ≤ W_k`, `π_k ≤ p_k` give `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k) ≤ v·Q_N v` (`form_two_ge`): the form is bounded below by a
diagonal one, which is what a sector bound reads.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DoorH3

open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Matrix
open scoped ArithmeticFunction










/-- `Φ` vanishes at the end of the window: `phiV L v L = 0`. -/
lemma phiV_end_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) : phiV L v L = 0 := by
  unfold phiV
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [qPt_re_kC_vendored hL hL.le le_rfl]
  unfold kC psiDirac
  rw [div_self hL.ne', sub_self]
  split_ifs <;> simp

/-- **The form at level 2.** `v·Q_N v = archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ(y) dy`, `L = log 2`, `Φ = phiV L v`: the prime
comb drops out. On the path: at the door's level 2 the form is archimedean plus pole only. -/
theorem form_two_vendored (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeil 2) N *ᵥ v =
      archPair (Real.log 2) (phiV (Real.log 2) v)
        + ∫ y in (0:ℝ)..Real.log 2, 2 * Real.cosh (y / 2) * phiV (Real.log 2) v y := by
  have hL := Real.log_pos one_lt_two
  have hD : IntervalIntegrable (fun y : ℝ => 2 * Real.cosh (y / 2)) volume 0 (Real.log 2) :=
    (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 _
  have hsplit : qForm (qWeil 2) v = qForm (qArch (Real.log 2)) v +
      (qForm (qDensity (Real.log 2) (fun y => 2 * Real.cosh (y / 2))) v +
        qForm (qDirac (Real.log 2) (Finset.Icc 1 ⌊(2:ℝ)⌋₊) (fun k => -(Λ k / Real.sqrt k))
          (fun k => Real.log k)) v) := by
    rw [← qForm_add_vendored, ← qForm_add_vendored]
    rfl
  rw [dotProduct_trunc_vendored, hsplit, qForm_qArch_vendored hL, qForm_qDensity_vendored hL hD, qForm_qDirac_vendored]
  have hfl : ⌊(2:ℝ)⌋₊ = 2 := by norm_num
  have hp : ∑ k ∈ Finset.Icc 1 ⌊(2:ℝ)⌋₊, -(Λ k / Real.sqrt k) * phiV (Real.log 2) v (Real.log k) = 0 := by
    rw [hfl]
    have : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [this, Finset.sum_pair (by norm_num)]
    simp only [ArithmeticFunction.vonMangoldt_apply_one, zero_div, neg_zero, zero_mul, zero_add]
    rw [show ((2:ℕ) : ℝ) = 2 by norm_num, phiV_end_vendored hL, mul_zero]
  rw [hp, add_zero]

/-- A bounded measurable function is interval integrable. -/
lemma intervalIntegrable_of_bound_vendored {f : ℝ → ℝ} (hm : Measurable f) {a b C : ℝ} (hab : a ≤ b)
    (hC : ∀ y ∈ Set.Ioc a b, |f y| ≤ C) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs]; exact hC y hy

lemma one_sub_cos_nonneg_vendored (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

/-- `w(y)(1 − cos(ωy))` is integrable on `[0, L]`. -/
lemma intervalIntegrable_levyW_one_sub_cos_vendored {L : ℝ} (hL : 0 < L) (ω : ℝ) :
    IntervalIntegrable (fun y => levyW y * (1 - Real.cos (ω * y))) volume 0 L := by
  refine intervalIntegrable_of_bound_vendored (f := fun y => levyW y * (1 - Real.cos (ω * y)))
    (C := (ω ^ 2 * L / 2) * (1 + 2 * L)) (measurable_levyW.mul (by fun_prop)) hL.le fun y hy => ?_
  have hy0 : 0 < y := hy.1
  have hw := levyW_nonneg hy0
  have hc0 := one_sub_cos_nonneg_vendored (ω * y)
  have hc1 : 1 - Real.cos (ω * y) ≤ (ω * y) ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := ω * y)]
  have hyw := abs_mul_levyW_le_vendored hy0
  rw [abs_of_nonneg (mul_nonneg hy0.le hw)] at hyw
  rw [abs_of_nonneg (mul_nonneg hw hc0)]
  calc levyW y * (1 - Real.cos (ω * y)) ≤ levyW y * ((ω * y) ^ 2 / 2) := mul_le_mul_of_nonneg_left hc1 hw
    _ = (ω ^ 2 * y / 2) * (y * levyW y) := by ring
    _ ≤ (ω ^ 2 * L / 2) * (1 + 2 * L) := by
        apply mul_le_mul _ (hyw.trans (by linarith [hy.2])) (mul_nonneg hy0.le hw) (by positivity)
        have : 0 ≤ ω ^ 2 := sq_nonneg ω
        have := hy.2
        gcongr

/-- `w(y)(Φ(0) − Φ(y))` is integrable on `[0, L]`. -/
lemma intervalIntegrable_levyW_phiV_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    IntervalIntegrable (fun y => levyW y * (phiV L v 0 - phiV L v y)) volume 0 L := by
  have hw := intervalIntegrable_mul_levyW_vendored hL
  have h : (fun y => levyW y * (phiV L v 0 - phiV L v y)) =
      fun y => ∑ i, ∑ j, v i * v j * (levyW y * ((qPt L 0 i.1 j.1).re - (qPt L y i.1 j.1).re)) := by
    funext y
    simp only [phiV, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  exact intervalIntegrable_fun_sum_vendored _ fun i _ => intervalIntegrable_fun_sum_vendored _ fun j _ =>
    (intervalIntegrable_FP_qPt_vendored hL hw i.1 j.1).const_mul _

/-- `Φ(0) − Φ(y) = Σ_k 4L ‖f̂_k‖² (1 − cos(πky/L))` on `[0, L]`. -/
lemma hasSum_phiV_sub_vendored {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => 4 * L * coef L v k * (1 - Real.cos (Real.pi * k * y / L)))
      (phiV L v 0 - phiV L v y) := by
  refine hasSum_of_eq_vendored (fun k => ?_) rfl ((hasSum_phiV_vendored hL le_rfl hL.le v).sub (hasSum_phiV_vendored hL hy0 hyL v))
  simp only [mul_zero, zero_div, Real.cos_zero]
  ring

lemma coef_summable_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) : Summable (coef L v) :=
  (hasSum_coef_vendored hL v).summable

lemma summable_coef_mul_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) {g : ℤ → ℝ} {B : ℝ}
    (hg : ∀ k, |g k| ≤ B) : Summable fun k => coef L v k * g k := by
  refine Summable.of_norm_bounded ((coef_summable_vendored hL v).mul_right B) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coef_nonneg_vendored L v k)]
  exact mul_le_mul_of_nonneg_left (hg k) (coef_nonneg_vendored L v k)

/-- **The Lévy energy is at least the diagonal one.** For `ω_k ≤ W_k` (bounded),
`Σ_k 4L ‖f̂_k‖² ω_k ≤ ∫₀ᴸ w(y)(Φ(0) − Φ(y)) dy`. -/
theorem levy_ge_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) (ω : ℤ → ℝ) {B : ℝ} (hB : ∀ k, |ω k| ≤ B)
    (hω : ∀ k, ω k ≤ levyCos L k) :
    ∑' k, 4 * L * coef L v k * ω k ≤ ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) := by
  have hs : Summable fun k => 4 * L * coef L v k * ω k := by
    have := (summable_coef_mul_vendored hL v hB).mul_left (4 * L)
    refine this.congr fun k => ?_
    ring
  refine hs.tsum_le_of_sum_le fun S => ?_
  have hint : ∀ k : ℤ, IntervalIntegrable (fun y => levyW y * (1 - Real.cos (Real.pi * k * y / L))) volume 0 L := by
    intro k
    have := intervalIntegrable_levyW_one_sub_cos_vendored hL (Real.pi * k / L)
    refine this.congr fun y _ => ?_
    rw [div_mul_eq_mul_div]
  calc ∑ k ∈ S, 4 * L * coef L v k * ω k
      ≤ ∑ k ∈ S, 4 * L * coef L v k * levyCos L k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hω k) (by have := coef_nonneg_vendored L v k; positivity)
    _ = ∑ k ∈ S, ∫ y in (0:ℝ)..L, 4 * L * coef L v k * (levyW y * (1 - Real.cos (Real.pi * k * y / L))) := by
        simp only [levyCos, intervalIntegral.integral_const_mul]
    _ = ∫ y in (0:ℝ)..L, ∑ k ∈ S, 4 * L * coef L v k * (levyW y * (1 - Real.cos (Real.pi * k * y / L))) :=
        (intervalIntegral.integral_finsetSum fun k _ => (hint k).const_mul _).symm
    _ = ∫ y in (0:ℝ)..L, levyW y * ∑ k ∈ S, 4 * L * coef L v k * (1 - Real.cos (Real.pi * k * y / L)) := by
        refine intervalIntegral.integral_congr fun y _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ ≤ ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) := by
        refine intervalIntegral.integral_mono_on hL.le ?_ (intervalIntegrable_levyW_phiV_vendored hL v) fun y hy => ?_
        · have : IntervalIntegrable (fun y => ∑ k ∈ S, 4 * L * coef L v k *
              (levyW y * (1 - Real.cos (Real.pi * k * y / L)))) volume 0 L :=
            intervalIntegrable_fun_sum_vendored _ fun k _ => (hint k).const_mul _
          refine this.congr fun y _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        · refine mul_le_mul_of_nonneg_left ?_ (levyW_nonneg'_vendored hy.1)
          refine sum_le_hasSum S (fun k _ => ?_) (hasSum_phiV_sub_vendored hL hy.1 hy.2 v)
          have := coef_nonneg_vendored L v k
          have := one_sub_cos_nonneg_vendored (Real.pi * k * y / L)
          positivity

/-- **The pole part is diagonal.** `∫₀ᴸ 2cosh(y/2) Φ(y) dy = Σ_k 4L ‖f̂_k‖² p_k`. -/
theorem hasSum_pole_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => 4 * L * coef L v k * poleCos L k)
      (∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y) := by
  have hsum := coef_summable_vendored hL v
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := L)
    (F := fun (k : ℤ) y => 2 * Real.cosh (y / 2) * (4 * L * coef L v k * Real.cos (Real.pi * k * y / L)))
    (f := fun y => 2 * Real.cosh (y / 2) * phiV L v y)
    (fun k _ => 2 * Real.cosh (L / 2) * (4 * L * coef L v k))
    (fun k => (by fun_prop : Continuous fun y : ℝ =>
      2 * Real.cosh (y / 2) * (4 * L * coef L v k * Real.cos (Real.pi * k * y / L))).aestronglyMeasurable)
    (fun k => by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.cosh (y / 2)), abs_mul,
        abs_of_nonneg (by have := coef_nonneg_vendored L v k; positivity : (0:ℝ) ≤ 4 * L * coef L v k)]
      have hc : |Real.cos (Real.pi * k * y / L)| ≤ 1 := Real.abs_cos_le_one _
      have hch : 2 * Real.cosh (y / 2) ≤ 2 * Real.cosh (L / 2) := by
        have : |y / 2| ≤ |L / 2| := by
          rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]; linarith [hy.2]
        linarith [Real.cosh_le_cosh.mpr this]
      have h4 : 0 ≤ 4 * L * coef L v k := by have := coef_nonneg_vendored L v k; positivity
      calc 2 * Real.cosh (y / 2) * (4 * L * coef L v k * |Real.cos (Real.pi * k * y / L)|)
          ≤ 2 * Real.cosh (L / 2) * (4 * L * coef L v k * 1) := by gcongr
        _ = _ := by ring)
    (by
      filter_upwards with y _
      exact (hsum.mul_left (4 * L)).mul_left (2 * Real.cosh (L / 2)))
    intervalIntegrable_const
    (by
      filter_upwards with y hy
      rw [Set.uIoc_of_le hL.le] at hy
      exact (hasSum_phiV_vendored hL hy.1.le hy.2 v).mul_left (2 * Real.cosh (y / 2)))
  refine hasSum_of_eq_vendored (fun k => ?_) rfl H
  unfold poleCos
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  ring

/-- **The form at level 2 is bounded below by a diagonal form.** For `c₀ ≤ c_L` and bounded `ω_k ≤ W_k`,
`π_k ≤ p_k` (`L = log 2`), `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k) ≤ v·Q_N v`. On the path: a sector bound for the door's
form reduces to weighted sums of the nonnegative `‖f̂_k‖²`. -/
theorem form_two_ge_vendored {N : ℕ} (v : Idx N → ℝ) (c₀ : ℝ) (hc : c₀ ≤ cArch (Real.log 2)) (ω π : ℤ → ℝ) {B : ℝ}
    (hωB : ∀ k, |ω k| ≤ B) (hπB : ∀ k, |π k| ≤ B) (hω : ∀ k, ω k ≤ levyCos (Real.log 2) k)
    (hπ : ∀ k, π k ≤ poleCos (Real.log 2) k) :
    4 * Real.log 2 * ∑' k, coef (Real.log 2) v k * (c₀ + ω k / 2 + π k) ≤ v ⬝ᵥ trunc (qWeil 2) N *ᵥ v := by
  set L := Real.log 2 with hLdef
  have hL : 0 < L := Real.log_pos one_lt_two
  rw [form_two_vendored]
  have hsum := coef_summable_vendored hL v
  have h0 : HasSum (fun k => 4 * L * coef L v k) (phiV L v 0) := by
    refine hasSum_of_eq_vendored (fun k => ?_) rfl (hasSum_phiV_vendored hL le_rfl hL.le v)
    simp
  have hΦ0 : 0 ≤ phiV L v 0 := h0.nonneg fun k => by have := coef_nonneg_vendored L v k; positivity
  have hE := levy_ge_vendored hL v ω hωB hω
  have hP := hasSum_pole_vendored hL v
  have hPle : ∑' k, 4 * L * coef L v k * π k ≤ ∫ y in (0:ℝ)..L, 2 * Real.cosh (y / 2) * phiV L v y := by
    rw [← hP.tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hP.summable
    · exact mul_le_mul_of_nonneg_left (hπ k) (by have := coef_nonneg_vendored L v k; positivity)
    · exact ((summable_coef_mul_vendored hL v hπB).mul_left (4 * L)).congr fun k => by ring
  have hA : archPair L (phiV L v) = cArch L * phiV L v 0 +
      (1 / 2) * ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) := by
    unfold archPair cArch; ring
  have hsω : Summable fun k => 4 * L * coef L v k * ω k :=
    ((summable_coef_mul_vendored hL v hωB).mul_left (4 * L)).congr fun k => by ring
  have hsπ : Summable fun k => 4 * L * coef L v k * π k :=
    ((summable_coef_mul_vendored hL v hπB).mul_left (4 * L)).congr fun k => by ring
  have hs0 : Summable fun k => 4 * L * coef L v k * c₀ := (hsum.mul_left (4 * L)).mul_right c₀
  have hexp : 4 * L * ∑' k, coef L v k * (c₀ + ω k / 2 + π k)
      = c₀ * phiV L v 0 + (1 / 2) * ∑' k, 4 * L * coef L v k * ω k + ∑' k, 4 * L * coef L v k * π k := by
    rw [← tsum_mul_left]
    have e1 : (fun k => 4 * L * (coef L v k * (c₀ + ω k / 2 + π k)))
        = fun k => (4 * L * coef L v k * c₀ + (1 / 2) * (4 * L * coef L v k * ω k)) + 4 * L * coef L v k * π k := by
      funext k; ring
    rw [e1, Summable.tsum_add (hs0.add (hsω.mul_left _)) hsπ, Summable.tsum_add hs0 (hsω.mul_left _),
      tsum_mul_left, tsum_mul_right, h0.tsum_eq]
    ring
  rw [hexp, hA]
  have := mul_le_mul_of_nonneg_right hc hΦ0
  linarith

end RH.DoorH3

#print axioms RH.DoorH3.form_two_vendored
#print axioms RH.DoorH3.levy_ge_vendored
#print axioms RH.DoorH3.hasSum_pole_vendored
#print axioms RH.DoorH3.form_two_ge_vendored
