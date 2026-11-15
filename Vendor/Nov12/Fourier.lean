-- VENDORED from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier): the module laid out at Gate A as Plans.Nov12.Fourier, minus the
-- declarations frozen in ['Def_U63_Fourier'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov08.ConnesQuadProp41
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_U63_Fourier

-- rh-lean's own. Builds on the intake module `Prop41` (compiled into .lake/intake_build).
/-!
# The Weil pairing of a trigonometric polynomial on `[0, L]` in the Fourier basis of period `2L`

For `f = Σ_k v_k U_k` on `[0, L]` (zero outside) and `0 ≤ y ≤ L`, the function `Φ(y) = phiV L v y` of the Weil pairing
(`qForm_eq_pairing`) is a cosine series with nonnegative coefficients in the Fourier basis of period `2L`:
`Φ(y) = 4L Σ_k ‖f̂_k‖² cos(πky/L)`, `f̂_k = fourierCoeffOn (0 < 2L) f k` (`hasSum_phiV`), and `Σ_k ‖f̂_k‖² = v·v/(2L)`
(`hasSum_coef`). Since `f` vanishes on `(L, 2L]`, the autocorrelation on `[0, L]` is the periodic one, which polarised
Parseval (`hasSum_conj_mul_fourierCoeffOn`) diagonalises. Every linear functional of `Φ` (the archimedean, pole and prime
parts of the Weil pairing) is therefore a sum over `k` of `‖f̂_k‖²` times its value on `cos(πk · /L)`: the form is
diagonal in this basis, which is what makes a sector bound checkable.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DoorH3

open MeasureTheory Complex RH.ConnesVS RH.ConnesVSQuad
open scoped ComplexConjugate

/-- Rewriting the terms and the value of a sum. -/
lemma hasSum_of_eq_vendored {α : Type*} [AddCommMonoid α] [TopologicalSpace α] {f g : ℤ → α} {a b : α}
    (hfg : ∀ k, f k = g k) (hab : a = b) (h : HasSum g b) : HasSum f a := by
  have : f = g := funext hfg
  subst this; subst hab; exact h

/-- **Polarised Parseval on `(a, b]`.** For `f`, `g` square-integrable on `(a, b]`,
`Σ_k conj(f̂_k) ĝ_k = (b − a)⁻¹ ∫_a^b conj(f) g`. -/
theorem hasSum_conj_mul_fourierCoeffOn_vendored {a b : ℝ} {f g : ℝ → ℂ} (hab : a < b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    HasSum (fun i => conj (fourierCoeffOn hab f i) * fourierCoeffOn hab g i)
      ((b - a)⁻¹ • ∫ x in a..b, conj (f x) * g x) := by
  have := Fact.mk (by linarith : 0 < b - a)
  rw [← add_sub_cancel a b] at hf hg
  have hf' := hf.memLp_liftIoc.haarAddCircle
  have hg' := hg.memLp_liftIoc.haarAddCircle
  have H := (fourierBasis (T := b - a)).hasSum_inner_mul_inner hf'.toLp hg'.toLp
  refine hasSum_of_eq_vendored (fun i => ?_) ?_ H
  · rw [← inner_conj_symm, ← (fourierBasis (T := b - a)).repr_apply_apply,
      ← (fourierBasis (T := b - a)).repr_apply_apply, fourierBasis_repr, fourierBasis_repr,
      fourierCoeff_congr_ae hf'.coeFn_toLp, fourierCoeff_congr_ae hg'.coeFn_toLp,
      fourierCoeff_liftIoc_eq, fourierCoeff_liftIoc_eq]
    have e : ∀ (b' : ℝ) (h : a < b') (F : ℝ → ℂ), b' = b → fourierCoeffOn h F i = fourierCoeffOn hab F i := by
      intro b' h F hb; subst hb; rfl
    rw [e _ _ f (add_sub_cancel a b), e _ _ g (add_sub_cancel a b)]
  · rw [MeasureTheory.L2.inner_def]
    have hint : ∫ x in a..b, conj (f x) * g x
        = ∫ x in a..a + (b - a), conj (f x) * g x := by rw [add_sub_cancel]
    rw [hint, ← AddCircle.integral_liftIoc_eq_intervalIntegral, ← AddCircle.integral_haarAddCircle]
    apply integral_congr_ae
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply]
    rw [mul_comm]
    rfl

/-- An integral over `[a, b] ⊇ [0, L]` of a function vanishing off `[0, L]` is its integral over `ℝ`. -/
lemma intervalIntegral_eq_integral_of_supp_vendored {L a b : ℝ} {G : ℝ → ℂ} (hG : ∀ x, x ∉ Set.Icc 0 L → G x = 0)
    (ha : a ≤ 0) (hb : L ≤ b) (hL : 0 ≤ L) : ∫ x in a..b, G x = ∫ x, G x := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hG x fun h => hx ?_
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A bounded, a.e.-strongly measurable function is square-integrable on `(a, b]`. -/
lemma memLp_Ioc_of_bound_vendored {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (a b : ℝ) : MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    rw [isFiniteMeasure_restrict]; exact measure_Ioc_lt_top.ne
  exact MemLp.of_bound hm.restrict C (Filter.Eventually.of_forall hC)

/-- Shifting `f` by `y` multiplies its Fourier coefficient on `(0, 2L]` by `exp(−πiky/L)`, when `f` vanishes off
`[0, L]` and `0 ≤ y ≤ L`. -/
lemma fourierCoeffOn_shift_vendored {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {f : ℝ → ℂ}
    (hf : ∀ x, x ∉ Set.Icc 0 L → f x = 0) (k : ℤ) :
    fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) (fun x => f (x - y)) k
      = conj (Complex.exp (2 * Real.pi * Complex.I * k * y / (2 * L))) *
          fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) f k := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [sub_zero, fourier_coe_apply, smul_eq_mul]
  set G : ℝ → ℂ := fun u => Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (u : ℂ) / ((2 * L : ℝ) : ℂ)) * f u
    with hG
  have hGs : ∀ x, x ∉ Set.Icc 0 L → G x = 0 := fun x hx => by simp [hG, hf x hx]
  have h1 : (∫ x in (0:ℝ)..2 * L, Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) /
      ((2 * L : ℝ) : ℂ)) * f (x - y))
      = conj (Complex.exp (2 * Real.pi * Complex.I * k * y / (2 * L))) * ∫ x in (0:ℝ)..2 * L, G (x - y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hG]
    rw [← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    push_cast
    ring
  rw [h1, intervalIntegral.integral_comp_sub_right G y,
    intervalIntegral_eq_integral_of_supp_vendored (a := 0 - y) (b := 2 * L - y) hGs (by linarith) (by linarith) hL.le,
    ← intervalIntegral_eq_integral_of_supp_vendored (a := 0) (b := 2 * L) hGs le_rfl (by linarith) hL.le]
  simp only [hG, Complex.real_smul]
  ring

/-- **The autocorrelation of `f` on `[0, L]` in the basis of period `2L`.** For `f` bounded, a.e.-strongly measurable
and vanishing off `[0, L]`, and `0 ≤ y ≤ L`: `(f* ∗ f)(y) = 2L Σ_k exp(πiky/L) ‖f̂_k‖²`, `f̂_k` the Fourier coefficients of
`f` on `(0, 2L]`. -/
theorem hasSum_convStar_self_vendored {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {f : ℝ → ℂ}
    (hm : AEStronglyMeasurable f volume) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hf : ∀ x, x ∉ Set.Icc 0 L → f x = 0) :
    HasSum (fun k : ℤ => Complex.exp (2 * Real.pi * Complex.I * k * y / (2 * L)) *
        ((‖fourierCoeffOn (by linarith : (0:ℝ) < 2 * L) f k‖ ^ 2 : ℝ) : ℂ))
      ((2 * L)⁻¹ * convStar f f y) := by
  have h2L : (0:ℝ) < 2 * L := by linarith
  have hgm : AEStronglyMeasurable (fun x => f (x - y)) volume :=
    hm.comp_measurePreserving (measurePreserving_sub_right volume y)
  have H := hasSum_conj_mul_fourierCoeffOn_vendored h2L (memLp_Ioc_of_bound_vendored hgm (fun x => hC (x - y)) 0 (2 * L))
    (memLp_Ioc_of_bound_vendored hm hC 0 (2 * L))
  have hconv : convStar f f y = ∫ x in (0:ℝ)..2 * L, conj (f (x - y)) * f x := by
    unfold convStar
    rw [intervalIntegral_eq_integral_of_supp_vendored (L := L) _ le_rfl (by linarith) hL.le]
    · rfl
    · intro x hx; simp [hf x hx]
  rw [hconv]
  refine hasSum_of_eq_vendored (fun k => ?_) ?_ H
  · rw [fourierCoeffOn_shift_vendored hL hy0 hyL hf k, map_mul, Complex.conj_conj, mul_assoc (Complex.exp _), Complex.conj_mul']
    push_cast
    ring
  · simp [Complex.real_smul]




lemma coef_nonneg_vendored (L : ℝ) {N : ℕ} (v : Idx N → ℝ) (k : ℤ) : 0 ≤ coef L v k := by
  unfold coef; split_ifs <;> positivity

lemma fV_supp_vendored {L : ℝ} {N : ℕ} (v : Idx N → ℝ) : ∀ x, x ∉ Set.Icc 0 L → fV L v x = 0 := by
  intro x hx
  simp [fV, Ub, Set.indicator_of_notMem hx]

lemma fV_measurable_vendored (L : ℝ) {N : ℕ} (v : Idx N → ℝ) : Measurable (fV L v) := by
  unfold fV Ub
  refine Finset.measurable_sum _ fun i _ => ?_
  exact measurable_const.mul ((by fun_prop : Continuous fun x : ℝ =>
    ((L ^ (-(1/2:ℝ)) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * x / L)).measurable.indicator
      measurableSet_Icc)

lemma fV_bound_vendored (L : ℝ) {N : ℕ} (v : Idx N → ℝ) :
    ∀ x, ‖fV L v x‖ ≤ ∑ i, |v i| * |L ^ (-(1/2:ℝ))| := by
  intro x
  unfold fV
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold Ub
  by_cases hx : x ∈ Set.Icc 0 L
  · rw [Set.indicator_of_mem hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * x / L)‖ = 1 := by
      rw [Complex.norm_exp]
      have : (2 * Real.pi * Complex.I * (i.1 : ℂ) * x / L).re = 0 := by
        simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
      rw [this, Real.exp_zero]
    rw [this, mul_one]
  · rw [Set.indicator_of_notMem hx, norm_zero]; positivity

/-- **`Φ` as a cosine series.** For `L > 0`, real `v` and `0 ≤ y ≤ L`:
`phiV L v y = Σ_k 4L ‖f̂_k‖² cos(πky/L)`, `f = Σ_j v_j U_j`, `f̂_k` its Fourier coefficients on `(0, 2L]`. On the path: every
part of the Weil pairing is a linear functional of `Φ`, so the door's form is diagonal in `k` with weights `‖f̂_k‖² ≥ 0`. -/
theorem hasSum_phiV_vendored {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => 4 * L * coef L v k * Real.cos (Real.pi * k * y / L)) (phiV L v y) := by
  have H := hasSum_convStar_self_vendored hL hy0 hyL (fV_measurable_vendored L v).aestronglyMeasurable (fV_bound_vendored L v) (fV_supp_vendored v)
  have Hre := (H.mul_left (2 * L : ℂ)).mapL Complex.reCLM
  rw [phiV_eq_vendored hL hy0, convStar_neg_vendored]
  have hC : (convStar (fV L v) (fV L v) y + star (convStar (fV L v) (fV L v) y)).re
      = 2 * (convStar (fV L v) (fV L v) y).re := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  rw [hC]
  have hval : Complex.reCLM ((2 * L : ℂ) * (((2 * L)⁻¹ : ℝ) * convStar (fV L v) (fV L v) y))
      = (convStar (fV L v) (fV L v) y).re := by
    have : (2 * L : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * L : ℝ) ≠ 0)
    rw [← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ this, one_mul]
    rfl
  rw [hval] at Hre
  refine hasSum_of_eq_vendored (fun k => ?_) rfl (Hre.mul_left 2)
  simp only [Complex.reCLM_apply, coef, dif_pos hL]
  have harg : 2 * Real.pi * Complex.I * k * y / (2 * L) = ((Real.pi * k * y / L : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Parseval for `f = Σ_j v_j U_j` on `(0, 2L]`.** `Σ_k ‖f̂_k‖² = v·v / (2L)`. -/
theorem hasSum_coef_vendored {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => coef L v k) ((v ⬝ᵥ v) / (2 * L)) := by
  have H := hasSum_phiV_vendored hL le_rfl hL.le v
  simp only [mul_zero, zero_div, Real.cos_zero, mul_one] at H
  rw [phiV_zero_vendored hL] at H
  refine hasSum_of_eq_vendored (fun k => ?_) ?_ (H.mul_left (1 / (4 * L)))
  · field_simp
  · field_simp; ring

end RH.DoorH3

#print axioms RH.DoorH3.hasSum_conj_mul_fourierCoeffOn_vendored
#print axioms RH.DoorH3.hasSum_phiV_vendored
#print axioms RH.DoorH3.hasSum_coef_vendored
