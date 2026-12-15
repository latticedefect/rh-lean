-- MOVED from intake/raw/plans_2026-11-20/alpo_remark/RemarkReader.lean@b75b7a677 (whole file, raw).
-- rh-lean's own (2026-11-20; Tom: "Yes, build it"). The one-sided door for the reader of remark.pdf (alpo.ge) item 5,
-- `E(X) = Σ_{n ≤ X} Λ(n) (X/n − 1) − X log X + (1 + γ) X`. Its Mellin transform is
-- `L(Λ, s)/(s(s − 1)) − 1/(s − 1)² + (1 + γ)/(s − 1)`, regular at `s = 1` (the constant `1 + γ` cancels the pole), so the
-- relation is taken with `D(s) = s`, `N = −zetaSing` and `E = dslope ((1 + γ) z − 1 − zetaReg′ z) 1` (entire because
-- `zetaReg′(1) = γ`), and the sealed `RH.OneSided.zetaReg_ne_zero_of_oneSided_general` applies; at a zero of `zetaReg`
-- off `1`, `zetaSing = −1/(s − 1) ≠ 0`, so the multiplier condition holds wherever it is needed.
-- Built on sealed statements only (Theorems/*), compiled with `lake env lean`. Intake only: not built, not in the DAG.
import Mathlib
import Theorems.Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_general
import Theorems.Thm_RH_OneSided_tail_primitive
import Theorems.Thm_RH_OneSided_locallyIntegrableOn_of_bound
import Theorems.Thm_RH_Collab_Mellin_LSeries_eq_mellinCont
import Theorems.Thm_RH_Collab_Mellin_deriv_zetaReg
import Theorems.Thm_RH_Collab_Mellin_LSeriesSummable_vonM
import Theorems.Thm_RH_Collab_Mellin_measurable_psum
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaSing
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaReg
import Theorems.Thm_RH_Collab_Mellin_zetaSing_of_ne
import Theorems.Thm_RH_Collab_Mellin_zetaReg_of_ne
import Theorems.Thm_DesertTargetAudit_V305_aesm_tailFun
import Theorems.Thm_DesertTargetAudit_V305_norm_tailFun
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.Remark

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-! ### The reader -/

/-- `E(x) = Σ_{n ≤ x} Λ(n) (x/n − 1) − x log x + (1 + γ) x`, the error of the first Riesz mean of `Λ(n)/n`. -/
def remarkErr (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k * (x / k - 1)) - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x

/-- The reader in the door's normalisation, `E(x) / √x`. -/
def remarkReader (x : ℝ) : ℝ := remarkErr x * x ^ (-(1 / 2 : ℝ))

/-- `Λ(n)/n` as a complex sequence. -/
def vonMdiv : ℕ → ℂ := fun n => vonM n / n

lemma remarkErr_cast (x : ℝ) :
    ((remarkErr x : ℝ) : ℂ) = (x : ℂ) * psum vonMdiv x - psum vonM x - (x : ℂ) * (Real.log x : ℂ)
      + ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ) := by
  have hs : ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k * (x / k - 1) : ℝ) : ℂ)
      = (x : ℂ) * psum vonMdiv x - psum vonM x := by
    simp only [psum, vonMdiv, vonM]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp only [remarkErr]
  push_cast
  rw [← hs]
  push_cast
  ring

lemma measurable_remarkErr : Measurable remarkErr := by
  have h : remarkErr = fun x : ℝ => ((x : ℂ) * psum vonMdiv x - psum vonM x - (x : ℂ) * (Real.log x : ℂ)
      + ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * (x : ℂ)).re := by
    funext x
    rw [← remarkErr_cast, Complex.ofReal_re]
  rw [h]
  exact Complex.measurable_re.comp
    ((((Complex.measurable_ofReal.mul (measurable_psum vonMdiv)).sub (measurable_psum vonM)).sub
      (Complex.measurable_ofReal.mul (Complex.measurable_ofReal.comp Real.measurable_log))).add
      (measurable_const.mul Complex.measurable_ofReal))

/-! ### Bounds -/

lemma vonMangoldt_le_self (k : ℕ) (hk : 1 ≤ k) : Λ k ≤ (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

/-- `0 ≤ E(x) + x log x − (1+γ) x ≤ x³` for `x ≥ 1`. -/
lemma sum_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k * (x / k - 1) ∧ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k * (x / k - 1) ≤ x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ x / k - 1 ∧ x / k - 1 ≤ x ∧ Λ k ≤ x := by
    intro k hk
    have hk1 := Finset.mem_Icc.mp hk
    have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1.1
    have hkx : (k : ℝ) ≤ x := (Nat.cast_le.mpr hk1.2).trans (Nat.floor_le hx0.le)
    refine ⟨?_, ?_, (vonMangoldt_le_self k hk1.1).trans hkx⟩
    · rw [sub_nonneg, le_div_iff₀ (by linarith)]
      linarith
    · have : x / k ≤ x := div_le_self hx0.le hk0
      linarith
  refine ⟨Finset.sum_nonneg (fun k hk => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hterm k hk).1), ?_⟩
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k * (x / k - 1)
      ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, x * x := Finset.sum_le_sum (fun k hk =>
        mul_le_mul (hterm k hk).2.2 (hterm k hk).2.1 (hterm k hk).1 hx0.le)
    _ = (⌊x⌋₊ : ℝ) * (x * x) := by simp
    _ ≤ x * (x * x) := mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le) (by positivity)
    _ = x ^ 3 := by ring

lemma abs_remarkErr_le {x : ℝ} (hx : 1 ≤ x) : |remarkErr x| ≤ 4 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  obtain ⟨h0, h1⟩ := sum_bounds hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hg0 : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hg1 : Real.eulerMascheroniConstant < 1 := Real.eulerMascheroniConstant_lt_two_thirds.trans (by norm_num)
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith
  have hxl : x * Real.log x ≤ x ^ 2 := by nlinarith
  have hxl0 : 0 ≤ x * Real.log x := mul_nonneg hx0.le hlog0
  have hgx : (1 + Real.eulerMascheroniConstant) * x ≤ 2 * x := by nlinarith
  have hgx0 : 0 ≤ (1 + Real.eulerMascheroniConstant) * x := by positivity
  unfold remarkErr
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_remarkReader_le {x : ℝ} (hx : 1 ≤ x) : |remarkReader x| ≤ 4 * x ^ (5 / 2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  unfold remarkReader
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
  calc |remarkErr x| * x ^ (-(1 / 2 : ℝ)) ≤ (4 * x ^ 3) * x ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_remarkErr_le hx) (Real.rpow_pos_of_pos hx0 _).le
    _ = 4 * x ^ (5 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx0]
        norm_num

lemma measurable_remarkReader : Measurable remarkReader :=
  measurable_remarkErr.mul (measurable_id.pow_const _)

lemma locallyIntegrableOn_remarkReader : LocallyIntegrableOn remarkReader (Ioi 1) := by
  refine RH.OneSided.locallyIntegrableOn_of_bound measurable_remarkReader
    (fun x => 4 * (max x 1) ^ (5 / 2 : ℝ)) ?_ ?_
  · intro a b hab
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_of_le_right zero_le_one) (max_le_max hab le_rfl) (by norm_num)) (by norm_num)
  · intro x hx
    rw [max_eq_left hx.le]
    exact abs_remarkReader_le hx.le

lemma integrableOn_tailFun_remark : IntegrableOn (tailFun remarkReader ((4 : ℝ) : ℂ)) (Ioi 1) := by
  have hmeas : AEStronglyMeasurable remarkReader (volume.restrict (Ioi (1 : ℝ))) :=
    measurable_remarkReader.aestronglyMeasurable
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) one_pos).const_mul 4)
    (aesm_tailFun _ hmeas _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) < x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  rw [norm_tailFun _ _ hx0, Complex.ofReal_re]
  calc x ^ (-(4 : ℝ) - 1 / 2) * |remarkReader x|
      ≤ x ^ (-(4 : ℝ) - 1 / 2) * (4 * x ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_remarkReader_le hx1.le) (Real.rpow_pos_of_pos hx0 _).le
    _ = 4 * x ^ (-2 : ℝ) := by
        rw [mul_left_comm, ← Real.rpow_add hx0]
        norm_num

/-! ### The four Mellin integrals -/

lemma norm_psum_vonM_le {x : ℝ} (hx : 0 ≤ x) : ‖psum vonM x‖ ≤ x ^ 2 := by
  have hc : psum vonM x = ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k : ℝ) : ℂ) := by simp [psum, vonM]
  rw [hc, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg))]
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, x := Finset.sum_le_sum (fun k hk => by
        have hk1 := Finset.mem_Icc.mp hk
        exact (vonMangoldt_le_self k hk1.1).trans ((Nat.cast_le.mpr hk1.2).trans (Nat.floor_le hx)))
    _ = (⌊x⌋₊ : ℝ) * x := by simp
    _ ≤ x * x := mul_le_mul_of_nonneg_right (Nat.floor_le hx) hx
    _ = x ^ 2 := by ring

lemma norm_psum_vonMdiv_le {x : ℝ} (hx : 0 ≤ x) : ‖psum vonMdiv x‖ ≤ x := by
  have hc : psum vonMdiv x = ((∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k / k : ℝ) : ℂ) := by
    simp [psum, vonMdiv, vonM]
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, 0 ≤ Λ k / k ∧ Λ k / k ≤ 1 := by
    intro k hk
    have hk1 := Finset.mem_Icc.mp hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1.1
    exact ⟨div_nonneg ArithmeticFunction.vonMangoldt_nonneg hk0.le,
      (div_le_one hk0).mpr (vonMangoldt_le_self k hk1.1)⟩
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun k hk => (hterm k hk).1))]
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k / k ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum (fun k hk => (hterm k hk).2)
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

/-- A measurable function bounded by `x^a`, `a < −1`, on `(1, ∞)` is integrable there. -/
lemma integrableOn_of_le_rpow {f : ℝ → ℂ} (hf : Measurable f) {a : ℝ} (ha : a < -1)
    (hb : ∀ x : ℝ, 1 < x → ‖f x‖ ≤ x ^ a) : IntegrableOn f (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt ha one_pos) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hb x hx

lemma norm_cpow_ofReal {x : ℝ} (hx : 0 < x) (z : ℂ) : ‖(x : ℂ) ^ z‖ = x ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx z

lemma integral_cpow_neg {s : ℂ} (hs : 1 < s.re) : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) = 1 / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hs2 : -s + 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

lemma integral_log_cpow {s : ℂ} (hs : 2 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) * (Real.log x : ℂ) = 1 / (s - 1) ^ 2 := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hw : (0 : ℝ) + 1 < (s - 1).re := by simp; linarith
  have hbd : ∀ t : ℝ, 1 ≤ t → |t⁻¹| ≤ t ^ (0 : ℝ) := by
    intro t ht
    rw [Real.rpow_zero, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ ht
  have hTP := RH.OneSided.tail_primitive (fun t => t⁻¹) measurable_inv 0 le_rfl hbd (s - 1) hw
  have hL : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-((s - 1) + 1)) * ((∫ t in (1 : ℝ)..x, t⁻¹ : ℝ) : ℂ)
      = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s) * (Real.log x : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [integral_inv_of_pos one_pos hx0, div_one]
    congr 2
    ring
  have hR : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s - 1)) * (((fun t : ℝ => t⁻¹) t : ℝ) : ℂ)
      = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans one_pos ht).ne'
    simp only [Complex.ofReal_inv]
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ht0]
    congr 1
    ring
  rw [← hL, hTP, hR, integral_cpow_neg (by linarith)]
  field_simp

/-- `LSeries (Λ(n)/n) (s − 1) = LSeries Λ s`, termwise. -/
lemma term_vonMdiv (s : ℂ) (n : ℕ) : LSeries.term vonMdiv (s - 1) n = LSeries.term vonM s n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.ne'
  have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * n := by
    conv_lhs => rw [show s = (s - 1) + 1 by ring]
    rw [Complex.cpow_add _ _ hn, Complex.cpow_one]
  rw [LSeries.term_of_ne_zero h.ne', LSeries.term_of_ne_zero h.ne', vonMdiv, hpow]
  have hp : (n : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hn h.1
  field_simp

lemma LSeries_vonMdiv (s : ℂ) : LSeries vonMdiv (s - 1) = LSeries vonM s := by
  simp only [LSeries]
  exact tsum_congr (term_vonMdiv s)

lemma LSeriesSummable_vonMdiv {s : ℂ} (hs : 1 < s.re) : LSeriesSummable vonMdiv (s - 1) := by
  have h := LSeriesSummable_vonM hs
  unfold LSeriesSummable at h ⊢
  simpa only [funext (term_vonMdiv s)] using h

/-! ### The Mellin relation -/

lemma deriv_zetaReg_one : deriv zetaReg 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have h1 : Tendsto zetaSing (𝓝[≠] 1) (𝓝 (zetaSing 1)) :=
    ((differentiable_zetaSing 1).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto zetaSing (𝓝[≠] 1) (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    tendsto_riemannZeta_sub_one_div.congr' (eventually_nhdsWithin_of_forall fun s hs => (zetaSing_of_ne hs).symm)
  have h3 : zetaSing 1 = deriv zetaReg 1 := dslope_same zetaReg 1
  rw [← h3]
  exact tendsto_nhds_unique h1 h2

/-- The relation's second coefficient, `E = dslope ((1 + γ) z − 1 − zetaReg′ z) 1`. -/
def remarkE : ℂ → ℂ :=
  dslope (fun z => ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * z - 1 - deriv zetaReg z) 1

lemma differentiable_remarkE : Differentiable ℂ remarkE := by
  have hdz : Differentiable ℂ (deriv zetaReg) :=
    (differentiable_zetaReg.contDiff (n := 2)).differentiable_deriv_two
  have hf : Differentiable ℂ (fun z => ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * z - 1 - deriv zetaReg z) :=
    (((differentiable_const _).mul differentiable_id).sub (differentiable_const _)).sub hdz
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn

lemma remarkE_of_ne {s : ℂ} (hs : s ≠ 1) :
    remarkE s = (((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * s - 1 - deriv zetaReg s) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [remarkE, dslope_of_ne _ hs, slope_def_field, deriv_zetaReg_one]
  push_cast
  congr 1
  ring

/-- **The Mellin relation of the remark's reader.** For `Re s > 4`,
`s · zetaReg(s) · ∫₁^∞ x^(−s−½) (E(x)/√x) dx = zetaSing(s) · zetaReg′(s) + remarkE(s) · zetaReg(s)`. -/
theorem remark_rel {s : ℂ} (hs : (4 : ℝ) < s.re) :
    s * zetaReg s * tailMellin remarkReader s = -((-zetaSing s) * deriv zetaReg s) + remarkE s * zetaReg s := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 2 < s.re := by linarith
  have hne1 : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  set g : ℂ := ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) with hg
  -- the integrand, rewritten
  have hint : ∀ x : ℝ, 1 < x → tailFun remarkReader s x
      = psum vonMdiv x * (x : ℂ) ^ (-((s - 1) + 1)) - psum vonM x * (x : ℂ) ^ (-(s + 1))
        - (x : ℂ) ^ (-s) * (Real.log x : ℂ) + g * (x : ℂ) ^ (-s) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hA : (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (x : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ (-(s + 1)) := by
      rw [← Complex.cpow_add _ _ hx']
      congr 1
      push_cast
      ring
    have hB : (x : ℂ) * (x : ℂ) ^ (-(s + 1)) = (x : ℂ) ^ (-s) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx']
      congr 1
      ring
    have hC : (x : ℂ) ^ (-((s - 1) + 1)) = (x : ℂ) ^ (-s) := by congr 1; ring
    simp only [tailFun, remarkReader]
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0.le, remarkErr_cast]
    calc (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (((x : ℂ) * psum vonMdiv x - psum vonM x - (x : ℂ) * (Real.log x : ℂ)
            + g * (x : ℂ)) * (x : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ))
        = ((x : ℂ) * psum vonMdiv x - psum vonM x - (x : ℂ) * (Real.log x : ℂ) + g * (x : ℂ))
            * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (x : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ)) := by ring
      _ = ((x : ℂ) * psum vonMdiv x - psum vonM x - (x : ℂ) * (Real.log x : ℂ) + g * (x : ℂ))
            * (x : ℂ) ^ (-(s + 1)) := by rw [hA]
      _ = psum vonMdiv x * ((x : ℂ) * (x : ℂ) ^ (-(s + 1))) - psum vonM x * (x : ℂ) ^ (-(s + 1))
            - ((x : ℂ) * (x : ℂ) ^ (-(s + 1))) * (Real.log x : ℂ)
            + g * ((x : ℂ) * (x : ℂ) ^ (-(s + 1))) := by ring
      _ = _ := by rw [hB, hC]
  -- integrability of the four pieces
  have hpow : ∀ x : ℝ, 1 < x → ∀ z : ℂ, ‖(x : ℂ) ^ z‖ = x ^ z.re := fun x hx z =>
    norm_cpow_ofReal (lt_trans one_pos hx) z
  have hcpow : ∀ z : ℂ, Measurable (fun x : ℝ => (x : ℂ) ^ z) := fun z =>
    Complex.measurable_ofReal.pow_const z
  have hrpow : ∀ x : ℝ, 1 < x → x * x ^ (-s.re) = x ^ (1 - s.re) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [show (1 - s.re) = 1 + (-s.re) by ring, Real.rpow_add hx0, Real.rpow_one]
  have hrpow2 : ∀ x : ℝ, 1 < x → x ^ 2 * x ^ (-(s.re + 1)) = x ^ (1 - s.re) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    congr 1
    push_cast
    ring
  have ha : IntegrableOn (fun x : ℝ => psum vonMdiv x * (x : ℂ) ^ (-((s - 1) + 1))) (Ioi 1) := by
    refine integrableOn_of_le_rpow ((measurable_psum _).mul (hcpow _)) (a := 1 - s.re) (by linarith) ?_
    intro x hx
    rw [norm_mul, hpow x hx, show (-((s - 1) + 1)).re = -s.re by simp, ← hrpow x hx]
    exact mul_le_mul_of_nonneg_right (norm_psum_vonMdiv_le (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hb : IntegrableOn (fun x : ℝ => psum vonM x * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    refine integrableOn_of_le_rpow ((measurable_psum _).mul (hcpow _)) (a := 1 - s.re) (by linarith) ?_
    intro x hx
    rw [norm_mul, hpow x hx, show (-(s + 1)).re = -(s.re + 1) by simp, ← hrpow2 x hx]
    exact mul_le_mul_of_nonneg_right (norm_psum_vonM_le (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have hc : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s) * (Real.log x : ℂ)) (Ioi 1) := by
    refine integrableOn_of_le_rpow ((hcpow _).mul (Complex.measurable_ofReal.comp Real.measurable_log))
      (a := 1 - s.re) (by linarith) ?_
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, hpow x hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx.le),
      show (-s).re = -s.re by simp, ← hrpow x hx, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hx0).trans (by linarith))
      (Real.rpow_nonneg hx0.le _)
  have hd : IntegrableOn (fun x : ℝ => g * (x : ℂ) ^ (-s)) (Ioi 1) := by
    refine Integrable.const_mul ?_ g
    refine integrableOn_of_le_rpow (hcpow _) (a := -s.re) (by linarith) ?_
    intro x hx
    rw [hpow x hx]
    simp
  -- the values
  have hO1 : psum vonMdiv =O[atTop] fun x : ℝ => x ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [one_mul, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hx]
    exact norm_psum_vonMdiv_le hx
  have hO2 : psum vonM =O[atTop] fun x : ℝ => x ^ (2 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [one_mul, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_psum_vonM_le hx
  have hI1 : ∫ x in Ioi (1 : ℝ), psum vonMdiv x * (x : ℂ) ^ (-((s - 1) + 1)) = LSeries vonM s / (s - 1) := by
    have h := LSeries_eq_mellinCont vonMdiv (by norm_num : (0 : ℝ) ≤ 1) hO1
      (w := s - 1) (by simp; linarith) (LSeriesSummable_vonMdiv hs1)
    rw [LSeries_vonMdiv, mellinCont] at h
    rw [h]
    field_simp
  have hI2 : ∫ x in Ioi (1 : ℝ), psum vonM x * (x : ℂ) ^ (-(s + 1)) = LSeries vonM s / s := by
    have h := LSeries_eq_mellinCont vonM (by norm_num : (0 : ℝ) ≤ 2) hO2 (w := s) hs2 (LSeriesSummable_vonM hs1)
    rw [mellinCont] at h
    rw [h]
    field_simp
  have hI3 := integral_log_cpow hs2
  have hI4 : ∫ x in Ioi (1 : ℝ), g * (x : ℂ) ^ (-s) = g * (1 / (s - 1)) := by
    rw [integral_const_mul, integral_cpow_neg hs1]
  have hT : tailMellin remarkReader s
      = LSeries vonM s / (s - 1) - LSeries vonM s / s - 1 / (s - 1) ^ 2 + g * (1 / (s - 1)) := by
    unfold tailMellin
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => hint x hx)]
    have h1 : IntegrableOn (fun x : ℝ => psum vonMdiv x * (x : ℂ) ^ (-((s - 1) + 1))
        - psum vonM x * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := ha.sub hb
    have h2 : IntegrableOn (fun x : ℝ => psum vonMdiv x * (x : ℂ) ^ (-((s - 1) + 1))
        - psum vonM x * (x : ℂ) ^ (-(s + 1)) - (x : ℂ) ^ (-s) * (Real.log x : ℂ)) (Ioi 1) := h1.sub hc
    rw [integral_add h2 hd, integral_sub h1 hc, integral_sub ha hb, hI1, hI2, hI3, hI4]
  -- the algebra
  have hd' := deriv_zetaReg hs1
  rw [LSeries_one_eq_riemannZeta hs1] at hd'
  rw [hT, remarkE_of_ne hne1, hd', zetaSing_of_ne hne1, zetaReg_of_ne hne1]
  field_simp
  ring

/-! ### The doors -/

/-- **One sign of the remark's reader at one exponent gives a zero-free half-plane.** If for one sign `σ`, one `e > 0`
and all `x ≥ X0`, `σ · E(x) ≤ C · x^(½ + e)`, then `ζ(s) ≠ 0` for `Re s > ½ + e`. Proof path: the one-sided (Landau)
family at the reader of remark.pdf item 5; with `e = ½ − η` it is the form "no zero right of `1 − η`" of its item 6. -/
theorem zeta_ne_zero_of_oneSided_remark_exponent (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (e : ℝ) (he : 0 < e)
    (C X0 : ℝ) (hbound : ∀ x : ℝ, X0 ≤ x → σ * remarkErr x ≤ C * x ^ (1 / 2 + e))
    (s : ℂ) (hs : 1 / 2 + e < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hne1 : s ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have habsσ : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := 4 * X1 ^ (5 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)
  have hone : ∀ x : ℝ, 1 < x → σ * remarkReader x ≤ max C K * x ^ e := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx.le he.le
    rcases le_or_gt X0 x with hX | hX
    · have h1' := hbound x hX
      have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc σ * remarkReader x = (σ * remarkErr x) * x ^ (-(1 / 2 : ℝ)) := by unfold remarkReader; ring
        _ ≤ (C * x ^ (1 / 2 + e)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1' hp.le
        _ = C * x ^ e := by
            rw [mul_assoc, ← Real.rpow_add hx0]
            congr 2
            ring
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc σ * remarkReader x ≤ |σ * remarkReader x| := le_abs_self _
        _ = |remarkReader x| := by rw [abs_mul, habsσ, one_mul]
        _ ≤ 4 * x ^ (5 / 2 : ℝ) := abs_remarkReader_le hx.le
        _ ≤ K := by
            rw [hK]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxX1 (by norm_num)) (by norm_num)
        _ ≤ K * x ^ e := le_mul_of_one_le_right hK0 hxe
        _ ≤ max C K * x ^ e := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  intro hz
  have hZ : zetaReg s = 0 := by rw [zetaReg_of_ne hne1, hz, mul_zero]
  have hN : (fun z => -zetaSing z) s ≠ 0 := by
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
    simp only [zetaSing_of_ne hne1, hz, zero_sub, neg_neg]
    exact one_div_ne_zero hsm1
  exact RH.OneSided.zetaReg_ne_zero_of_oneSided_general remarkReader (fun z => z) (fun z => -zetaSing z) remarkE
    differentiable_id differentiable_zetaSing.neg differentiable_remarkE
    (fun t ht => Complex.ofReal_ne_zero.mpr (by linarith))
    locallyIntegrableOn_remarkReader 4 integrableOn_tailFun_remark (fun z hz => remark_rel hz)
    σ hσ e (max C K) he hone s hs hN hZ

/-- **One sign of the remark's reader at every exponent gives RH.** If for one sign `σ` and every `e > 0` there are
`C, X0` with `σ · E(x) ≤ C · x^(½ + e)` for all `x ≥ X0`, then `RiemannHypothesis`. Proof path: the one-sided (Landau)
family at the reader of remark.pdf item 5, `E(X) = Σ_{n ≤ X} Λ(n)(X/n − 1) − X log X + (1 + γ) X`. -/
theorem riemannHypothesis_of_oneSided_remark (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ e : ℝ, 0 < e → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → σ * remarkErr x ≤ C * x ^ (1 / 2 + e)) :
    RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => ?_)
  set e : ℝ := (s.re - 1 / 2) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  obtain ⟨C, X0, h⟩ := hbound e he0
  exact zeta_ne_zero_of_oneSided_remark_exponent σ hσ e he0 C X0 h s (by rw [he]; linarith)

end RH.Remark

#print axioms RH.Remark.remark_rel
#print axioms RH.Remark.zeta_ne_zero_of_oneSided_remark_exponent
#print axioms RH.Remark.riemannHypothesis_of_oneSided_remark
