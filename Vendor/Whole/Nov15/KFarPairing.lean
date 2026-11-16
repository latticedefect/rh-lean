-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/KFarPairing.lean@73742b16 (whole file, sealed as it is; source sha256 9ba4f639fd34ab0c80a7aa59a920f067118358d0024ddaa295b87ee5d10c2c34): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). The far pairing of the `ℚ(i)` form on mirror windows.
-- On an even window of zero pole moment, `weilFormK ≤ 2 weilForm + 2 (primeComb − primeCombChi) + (π + log 4) ‖g‖²`
-- (`weilFormK_le_of_poleFree`: the kernel identity `k_χ − k = π sech(πτ) + log 4` and Plancherel, as in
-- `RH.QiChain.weilFormK_three_ge`, at every level). On the mirror window of a pole-free piece the two prime combs are
-- finite sums read on the cross-correlation; Abel summation with the weights `Λ(n)` and `Λ(n) χ₋₄(n)` turns them into
-- dilation averages of `ψ(x) − x` and of `ψ(x, χ₋₄) = Σ_{n ≤ x} Λ(n) χ₋₄(n)`. Hence `pfK_far_bound`: positivity of the
-- `ℚ(i)` form on even pole-free windows bounds one side of the dilation average of `ψ(x) − x + ψ(x, χ₋₄)` by `C x^{1/2}`.
-- No stationary form of `weilFormChi` is needed: the mirror windows are even. What is not here: the Landau door for this
-- reader (with `ζ · L(·, χ₋₄)`). Compile against `.lake/intake_build`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.PhotonFreeDoor
import Definitions.Def_U63_QiChain
import Vendor.Nov11.QiChain
import Theorems.Thm_RH_QiChain_primeCombChi_eq_of_le
import Theorems.Thm_RH_QiChain_weilFormK_eq_of_le
import Theorems.Thm_RH_QiChain_pfLevelK_mono
import Theorems.Thm_RH_QiChain_primeComb_three
import Theorems.Thm_RH_QiChain_integrable_sq_window
import Theorems.Thm_RH_QiChain_abs_autocorr_le
import Theorems.Thm_RH_QiChain_weilFormK_three_ge
import Theorems.Thm_RH_QiChain_pfLevelK_three
import Theorems.Thm_RH_QiChain_gapK_three
import Theorems.Thm_RH_QiChain_pfLevelK_of_gapK
import Theorems.Thm_RH_QiChain_pfLevelK_succ_of_K3
import Theorems.Thm_RH_QiChain_thesisRH_of_pfLevelK
import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK
import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK_ge_four
import Definitions.Def_U63_DedekindGaussian
import Vendor.Nov08.DedekindGaussian
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_cases
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_two
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weightK_nonneg
import Theorems.Thm_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi
import Theorems.Thm_RH_Plans_DedekindGaussian_primeCombChi_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weilFormK_three
import Theorems.Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub
import Theorems.Thm_RH_Plans_DedekindGaussian_re_cot_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep RH.Thesis RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-! ### The twisted summatory function -/

/-- `ψ(t, χ₋₄) = Σ_{n ≤ t} Λ(n) χ₋₄(n)`. -/
def psiChi (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k * chi4 k

/-- The dilation average of `ψ(·, χ₋₄)` against a weight `k` on `[1, w]`. -/
def dilAvgChi (k : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ U in (1 : ℝ)..w, psiChi (x * U) * k U

lemma abs_chi4_le (n : ℕ) : |chi4 n| ≤ 1 := by
  rcases chi4_cases n with h | h | h <;> rw [h] <;> norm_num

lemma measurable_psiChi : Measurable psiChi :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k * chi4 k)).comp Nat.measurable_floor

lemma abs_psiChi_le {t : ℝ} (ht : 0 ≤ t) : |psiChi t| ≤ t ^ 2 + 1 := by
  unfold psiChi
  have hn : ((⌊t⌋₊ : ℕ) : ℝ) ≤ t := Nat.floor_le ht
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊t⌋₊, |Λ k * chi4 k| ≤ ((⌊t⌋₊ : ℕ) : ℝ) := by
    intro k hk
    have hk1 := Finset.mem_Icc.mp hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1.1
    have h1 : |Λ k| ≤ (k : ℝ) := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h2 := Real.log_le_sub_one_of_pos hkpos
      have h3 : Λ k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      linarith
    rw [abs_mul]
    calc |Λ k| * |chi4 k| ≤ (k : ℝ) * 1 := mul_le_mul h1 (abs_chi4_le k) (abs_nonneg _) (Nat.cast_nonneg k)
      _ ≤ ((⌊t⌋₊ : ℕ) : ℝ) := by rw [mul_one]; exact_mod_cast hk1.2
  calc |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, Λ k * chi4 k|
      ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, |Λ k * chi4 k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 ⌊t⌋₊, ((⌊t⌋₊ : ℕ) : ℝ) := Finset.sum_le_sum hterm
    _ = (⌊t⌋₊ : ℝ) * (⌊t⌋₊ : ℝ) := by simp
    _ ≤ t * t := mul_le_mul hn hn (Nat.cast_nonneg _) ht
    _ ≤ t ^ 2 + 1 := by nlinarith

/-! ### Abel summation with general weights; the change of variable for a general reader -/

/-- **Abel summation against a kernel vanishing at the right end.** For weights `c` with `c 0 = 0`, `F` with derivative
`F′` on `[1, D]`, `F′` continuous there, `F(D) = 0`:
`Σ_{n ≤ D} F(n) c(n) = −∫₁^D (Σ_{n ≤ t} c(n)) F′(t) dt`. -/
theorem sum_weight_eq_neg_integral (c : ℕ → ℝ) (hc0 : c 0 = 0) (F F' : ℝ → ℝ) {D : ℝ} (h1D : 1 ≤ D)
    (hd : ∀ t ∈ Icc (1 : ℝ) D, HasDerivAt F (F' t) t) (hc : ContinuousOn F' (Icc (1 : ℝ) D)) (hFD : F D = 0) :
    ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * c k = -∫ t in (1 : ℝ)..D, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * F' t := by
  have hderiv : ∀ t ∈ Icc (1 : ℝ) D, deriv F t = F' t := fun t ht => (hd t ht).deriv
  have habel := sum_mul_eq_sub_integral_mul₀ (f := F) c hc0 D
    (fun t ht => (hd t ht).differentiableAt)
    ((hc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  rw [hFD, zero_mul, zero_sub] at habel
  have hsumL : ∑ k ∈ Finset.Icc 0 ⌊D⌋₊, F k * c k = ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, F k * c k :=
    sum_Icc_zero_eq (fun k => F k * c k) (by simp [hc0]) _
  rw [hsumL] at habel
  rw [habel, intervalIntegral.integral_of_le h1D]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  show deriv F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * F' t
  rw [hderiv t ⟨ht.1.le, ht.2⟩, sum_Icc_zero_eq c hc0, mul_comm]

/-- The change of variable `t = x U` for a general measurable reader `e` with `|e(t)| ≤ t² + 1`:
`∫₁^{w x} e(t) Fk′(t) dt = x^(-1/2) ∫₁^w e(x U) kap(U) dU` for `T = log x + c`. -/
lemma integral_gen_Fk'_eq (e : ℝ → ℝ) (hem : Measurable e) (heb : ∀ t : ℝ, 0 ≤ t → |e t| ≤ t ^ 2 + 1)
    {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') {c w x : ℝ}
    (hx : 1 ≤ x) (hw1 : 1 < w) (hz : ∀ r : ℝ, r ≤ -c → X r = 0 ∧ X' r = 0) :
    ∫ t in (1 : ℝ)..(w * x), e t * Fk' X X' (Real.log x + c) t
      = x ^ (-(1 / 2 : ℝ)) * ∫ U in (1 : ℝ)..w, e (x * U) * kap X X' c U := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hxi0 : (0 : ℝ) < x⁻¹ := inv_pos.mpr hx0
  have hscale := intervalIntegral.integral_comp_mul_left (a := x⁻¹) (b := w)
    (fun t => e t * Fk' X X' (Real.log x + c) t) hx0.ne'
  rw [mul_inv_cancel₀ hx0.ne', smul_eq_mul] at hscale
  have hmain : ∫ t in (1 : ℝ)..(w * x), e t * Fk' X X' (Real.log x + c) t
      = x * ∫ U in x⁻¹..w, e (x * U) * Fk' X X' (Real.log x + c) (x * U) := by
    rw [hscale, mul_comm w x, ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul]
  have hpt : ∀ U ∈ Set.uIcc x⁻¹ w, e (x * U) * Fk' X X' (Real.log x + c) (x * U)
      = x ^ (-(3 / 2 : ℝ)) * (e (x * U) * kap X X' c U) := by
    intro U hU
    rw [Set.uIcc_of_le (hxi.trans hw1.le)] at hU
    have hU0 : (0 : ℝ) < U := lt_of_lt_of_le hxi0 hU.1
    rcases le_or_gt U 1 with h1 | h1
    · have hlog : Real.log U ≤ 0 := Real.log_nonpos hU0.le h1
      have hr : Real.log (x * U) - (Real.log x + c) ≤ -c := by
        rw [Real.log_mul hx0.ne' hU0.ne']
        linarith
      unfold Fk'
      rw [(hz _ hr).1, (hz _ hr).2, kap_of_le_one hz h1]
      simp
    · unfold Fk' kap
      rw [max_eq_left h1.le, Real.mul_rpow hx0.le hU0.le, Real.log_mul hx0.ne' hU0.ne']
      have e' : Real.log x + Real.log U - (Real.log x + c) = Real.log U - c := by ring
      rw [e']
      ring
  rw [hmain, intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hkc : Continuous (kap X X' c) := continuous_kap hXc hX'c c
  obtain ⟨Kb, hKb⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := kap X X' c) (s := Icc x⁻¹ w)
    hkc.continuousOn
  have hmeas : Measurable (fun U : ℝ => e (x * U) * kap X X' c U) :=
    (hem.comp (measurable_const.mul measurable_id)).mul hkc.measurable
  have hbd : ∀ U ∈ Ioc x⁻¹ w, |e (x * U) * kap X X' c U| ≤ ((x * w) ^ 2 + 1) * Kb := by
    intro U hU
    have hU0 : (0 : ℝ) < U := lt_trans hxi0 hU.1
    have hxU : (0 : ℝ) ≤ x * U := mul_nonneg hx0.le hU0.le
    have hKU : |kap X X' c U| ≤ Kb := by simpa using hKb U ⟨hU.1.le, hU.2⟩
    have hKb0 : 0 ≤ Kb := le_trans (abs_nonneg _) hKU
    rw [abs_mul]
    refine mul_le_mul ((heb _ hxU).trans ?_) hKU (abs_nonneg _) (by positivity)
    have : x * U ≤ x * w := mul_le_mul_of_nonneg_left hU.2 hx0.le
    nlinarith
  have hi1 : IntervalIntegrable (fun U : ℝ => e (x * U) * kap X X' c U) volume x⁻¹ 1 :=
    intervalIntegrable_of_bound hmeas hxi (fun U hU => hbd U ⟨hU.1, hU.2.trans hw1.le⟩)
  have hi2 : IntervalIntegrable (fun U : ℝ => e (x * U) * kap X X' c U) volume 1 w :=
    intervalIntegrable_of_bound hmeas hw1.le (fun U hU => hbd U ⟨lt_of_le_of_lt hxi hU.1, hU.2⟩)
  have hzero : ∫ U in x⁻¹..(1 : ℝ), e (x * U) * kap X X' c U = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun U hU => by
      rw [Set.uIcc_of_le hxi] at hU
      show e (x * U) * kap X X' c U = 0
      rw [kap_of_le_one hz hU.2, mul_zero])]
    simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [hzero, zero_add] at hsplit
  rw [← hsplit]
  have e1 : x * (x ^ (-(3 / 2 : ℝ)) * ∫ U in (1 : ℝ)..w, e (x * U) * kap X X' c U)
      = (x * x ^ (-(3 / 2 : ℝ))) * ∫ U in (1 : ℝ)..w, e (x * U) * kap X X' c U := by ring
  have e2 : x * x ^ (-(3 / 2 : ℝ)) = x ^ (-(1 / 2 : ℝ)) := by
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]
    norm_num
  rw [e1, e2]

/-! ### The `ℚ(i)` form on an even window of zero pole moment -/

/-- **The `ℚ(i)` form against twice the form of `ℚ`.** On an even window of zero pole moment,
`weilFormK x g ≤ 2 weilForm x g + 2 (primeComb x g − primeCombChi x g) + (π + log 4) ∫ g²`.
Proof path: positivity of the `ℚ(i)` form then bounds the form of `ℚ` and the two prime combs from one side. -/
theorem weilFormK_le_of_poleFree {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilFormK x g ≤ 2 * weilForm x g + 2 * (primeComb x g - primeCombChi x g)
      + (Real.pi + Real.log 4) * ∫ w, g w ^ 2 := by
  set N := ∫ w, g w ^ 2 with hN
  set I := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ with hI
  set S := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) with hS
  set P := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 with hP
  have hint1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have hint0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcont : Continuous (fun τ : ℝ => Real.pi / Real.cosh (Real.pi * τ)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun τ => (Real.cosh_pos _).ne')
  have hbdd : ∀ τ : ℝ, ‖Real.pi / Real.cosh (Real.pi * τ)‖ ≤ Real.pi := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    exact div_le_self Real.pi_pos.le (Real.one_le_cosh _)
  have hint2 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) :=
    (hint0.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)).integrableOn
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ = I + S + Real.log 4 * P := by
    have hpt : ∀ τ, cosTransform g τ ^ 2 * archKernelChi τ
        = cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
          + Real.log 4 * cosTransform g τ ^ 2 := by
      intro τ
      have := archKernelChi_sub_archKernel τ
      rw [show archKernelChi τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 4) by linarith]
      ring
    simp_rw [hpt]
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) := hint1.add hint2
    have h3 : IntegrableOn (fun τ => Real.log 4 * cosTransform g τ ^ 2) (Set.Ioi 0) :=
      hint0.integrableOn.const_mul _
    rw [integral_add h12 h3, integral_add hint1 hint2, integral_const_mul]
  have hPl : P = Real.pi * N := RH.Thesis.Base.plancherel_window hg
  have hSle : S ≤ Real.pi * P := by
    have hmono := setIntegral_mono_on hint2 (hint0.integrableOn.const_mul Real.pi) measurableSet_Ioi
      (fun τ _ => (by
        have h1 : Real.pi / Real.cosh (Real.pi * τ) ≤ Real.pi := div_le_self Real.pi_pos.le (Real.one_le_cosh _)
        show cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) ≤ Real.pi * cosTransform g τ ^ 2
        nlinarith [sq_nonneg (cosTransform g τ)]))
    rw [integral_const_mul] at hmono
    exact hmono
  have hW : weilForm x g = (1 / Real.pi) * I - 2 * primeComb x g := by
    unfold weilForm
    rw [hM]
    ring
  have hK : weilFormK x g
      = weilForm x g + ((1 / Real.pi) * (I + S + Real.log 4 * P) - 2 * primeCombChi x g) := by
    unfold weilFormK weilFormChi
    rw [hsplit]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have e0 : ∀ y : ℝ, (1 / Real.pi) * (Real.pi * y) = y := fun y => by
    rw [← mul_assoc, one_div_mul_cancel hpi0, one_mul]
  have h1 : (1 / Real.pi) * S ≤ Real.pi * N := by
    have h := mul_le_mul_of_nonneg_left hSle (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    rw [hPl, e0] at h
    exact h
  have e2 : (1 / Real.pi) * (I + S + Real.log 4 * P)
      = (1 / Real.pi) * I + (1 / Real.pi) * S + Real.log 4 * N := by
    rw [hPl, mul_add, mul_add, show Real.log 4 * (Real.pi * N) = Real.pi * (Real.log 4 * N) by ring, e0]
  rw [hK, hW, e2]
  have e3 : (Real.pi + Real.log 4) * N = Real.pi * N + Real.log 4 * N := by ring
  linarith

/-! ### The mirror window's autocorrelation and combs -/

lemma integral_sq_eq_autocorr (g : ℝ → ℝ) : ∫ w, g w ^ 2 = autocorr g 0 := by
  unfold autocorr
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show g w ^ 2 = g w * g (w + 0)
  rw [add_zero, sq]

/-- Past the piece's length, the mirror window's autocorrelation is the cross-correlation of the piece and its mirror. -/
lemma autocorr_mirrorWin {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a) (hS : a < S) {s : ℝ}
    (hs : a < s) :
    autocorr (mirrorWin a S p) s = crossCorr (fun w => p (a - w)) p (s - S) := by
  have hr := isBump_reflect hp
  have hr' : IsBump 0 (a + S) (fun w => p (a - w)) := hr.mono le_rfl (by linarith)
  have hsS : IsBump (0 + S) (a + S) (shift S p) := hp.shift S
  have hs' : IsBump 0 (a + S) (shift S p) := hsS.mono (by linarith) le_rfl
  unfold mirrorWin
  rw [autocorr_shift, autocorr_add hr' hs', hr.autocorr_far (by linarith), autocorr_shift,
    hp.autocorr_far (by linarith), crossCorr_right_zero hr hsS (by linarith) (by linarith), crossCorr_shift]
  ring

lemma autocorr_mirrorWin_zero {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a) (hS : a < S) :
    autocorr (mirrorWin a S p) 0 = autocorr (fun w => p (a - w)) 0 + autocorr p 0 := by
  have hr := isBump_reflect hp
  have hr' : IsBump 0 (a + S) (fun w => p (a - w)) := hr.mono le_rfl (by linarith)
  have hsS : IsBump (0 + S) (a + S) (shift S p) := hp.shift S
  have hs' : IsBump 0 (a + S) (shift S p) := hsS.mono (by linarith) le_rfl
  unfold mirrorWin
  rw [autocorr_shift, autocorr_add hr' hs', autocorr_shift, crossCorr_right_zero hr hsS (by linarith) le_rfl,
    crossCorr_shift, crossCorr_zero_left hr hp (by linarith)]
  ring

/-- A weighted prime comb of the mirror window is a finite sum of the kernel `Fk` read on the cross-correlation. -/
lemma comb_mirrorWin (c : ℕ → ℝ) {a S : ℝ} {p : ℝ → ℝ} (hp : IsBump 0 a p) (ha : 0 < a)
    (ha2 : a < Real.log 2) (hS : a < S) {D : ℝ} (hD : Real.exp (S + a) ≤ D) :
    ∑ n ∈ Finset.Icc 1 ⌊Real.exp (S + a)⌋₊,
        Λ n * c n / Real.sqrt (n : ℝ) * autocorr (mirrorWin a S p) (Real.log (n : ℝ))
      = ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, Fk (crossCorr (fun w => p (a - w)) p) S k * (Λ k * c k) := by
  have hr := isBump_reflect hp
  have hterm : ∀ n : ℕ, Λ n * c n / Real.sqrt (n : ℝ) * autocorr (mirrorWin a S p) (Real.log (n : ℝ))
      = Fk (crossCorr (fun w => p (a - w)) p) S n * (Λ n * c n) := by
    intro n
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hΛ : Λ n = 0 := by
        interval_cases n
        · simp
        · exact ArithmeticFunction.vonMangoldt_apply_one
      rw [hΛ]
      simp
    · have hlog : a < Real.log (n : ℝ) := by
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        exact lt_of_lt_of_le ha2 (Real.log_le_log two_pos h2)
      rw [autocorr_mirrorWin hp ha hS hlog]
      unfold Fk
      rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      ring
  rw [Finset.sum_congr rfl (fun n _ => hterm n)]
  refine Finset.sum_subset (fun n hn => ?_) (fun n hnD hnl => ?_)
  · rw [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono hD)⟩
  · rw [Finset.mem_Icc] at hnD
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnl
    rcases hnl with h | h
    · omega
    · have hlt : Real.exp (S + a) < (n : ℝ) := Nat.lt_of_floor_lt h
      have hlog := Real.log_lt_log (Real.exp_pos (S + a)) hlt
      rw [Real.log_exp] at hlog
      unfold Fk
      rw [crossCorr_zero_right hr hp (by linarith), mul_zero, zero_mul]

/-- The pole integral of a pole-free pair vanishes. -/
lemma integral_pole_mirror_eq_zero {a : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ) {S B : ℝ} (hS : a < S)
    (hB : S + a ≤ B) :
    ∫ y in (0 : ℝ)..B, Real.exp (y / 2) * crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) = 0 := by
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  have h1 : lap (polePiece φ) (1 / 2) = 0 := by
    rw [lap_polePiece hφ]
    norm_num
  have hcongr : ∫ y in (0 : ℝ)..B,
        ((Real.exp (y / 2) * crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) : ℝ) : ℂ)
      = ∫ y in (0 : ℝ)..B, Complex.exp (y * (1 / 2))
          * ((crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr (fun y _ => ?_)
    show ((Real.exp (y / 2) * crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) : ℝ) : ℂ)
      = Complex.exp (y * (1 / 2)) * ((crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have key : ((∫ y in (0 : ℝ)..B,
      Real.exp (y / 2) * crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) (y - S) : ℝ) : ℂ) = 0 := by
    rw [← intervalIntegral.integral_ofReal, hcongr,
      integral_cexp_shift_eq_lap (X := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ)) (c := S) (L := B)
        (fun r hr' => crossCorr_zero_left hr hp (by linarith))
        (fun r hr' => crossCorr_zero_right hr hp (by linarith)) (1 / 2),
      lap_crossCorr hr hp, h1, mul_zero, mul_zero]
  exact_mod_cast key

/-! ### Positivity of the `ℚ(i)` form is one side of a dilation average of `ψ(x) − x + ψ(x, χ₋₄)` -/

/-- **The far pairing of the `ℚ(i)` form, one side.** If the `ℚ(i)` form is nonnegative on every even window of zero
pole moment, then for a piece `φ` on `[0, a]` with pole-free piece `p = φ″ − φ/4`, the weight `kap` of the pair
`(p(a − ·), p)` and `w = e^{2a+2δ}`, there is a constant `C` with
`−x^(-1/2) · (dilAvgP kap w x + dilAvgChi kap w x) ≤ C` for all `x ≥ 1`.
Proof path: the hypothesis of the Landau door for the reader `ψ(x) − x + ψ(x, χ₋₄)` of `ζ · L(·, χ₋₄)`, from which
`WeilCriterionK` follows without the explicit formula of `L(·, χ₋₄)`. -/
theorem pfK_far_bound (hpos : ∀ x : ℝ, 1 < x → PFLevelK x) {a δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBump 0 a φ)
    (ha : 0 < a) (hδ : 0 < δ) (hlen : a + a + 2 * δ < Real.log 2) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -(x ^ (-(1 / 2 : ℝ)) *
          (dilAvgP (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x
            + dilAvgChi (kap (crossCorr (fun w => polePiece φ (a - w)) (polePiece φ))
              (crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ))) (a + δ))
              (Real.exp (a + a + 2 * δ)) x)) ≤ C := by
  have hp := isBump_polePiece hφ
  have hr := isBump_reflect hp
  set X : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (polePiece φ) with hXdef
  set X' : ℝ → ℝ := crossCorr (fun w => polePiece φ (a - w)) (deriv (polePiece φ)) with hX'def
  have hv1 : ContDiff ℝ 1 (polePiece φ) := hp.smooth.of_le (by exact_mod_cast le_top)
  have hdv := isBump_deriv hp
  have hXd : ∀ r : ℝ, HasDerivAt X (X' r) r := fun r =>
    hasDerivAt_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport r
  have hXc : Continuous X := continuous_crossCorr hr.continuous hr.hasCompactSupport hv1 hp.hasCompactSupport
  have hX'c : Continuous X' :=
    continuous_crossCorr_deriv hr.continuous hr.hasCompactSupport (contDiff_one_deriv_of_smooth hp.smooth)
      hp.hasCompactSupport
  have hXl : ∀ r : ℝ, r < -a → X r = 0 := fun r hr' => crossCorr_zero_left hr hp hr'
  have hXr : ∀ r : ℝ, a < r → X r = 0 := fun r hr' => crossCorr_zero_right hr hp hr'
  have hX'l : ∀ r : ℝ, r < -a → X' r = 0 := fun r hr' => crossCorr_zero_left hr hdv hr'
  have hz : ∀ r : ℝ, r ≤ -(a + δ) → X r = 0 ∧ X' r = 0 := fun r hr' =>
    ⟨hXl r (by linarith), hX'l r (by linarith)⟩
  have hcs : HasCompactSupport X :=
    HasCompactSupport.intro (isCompact_Icc (a := -a) (b := a)) (fun r hr' => by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr'
      rcases hr' with h | h
      · exact hXl r h
      · exact hXr r h)
  obtain ⟨Mx, hMx⟩ := hXc.bounded_above_of_compact_support hcs
  have hM : ∀ r : ℝ, |X r| ≤ Mx := fun r => by simpa using hMx r
  refine ⟨(weilS (fun w => polePiece φ (a - w)) + weilS (polePiece φ))
      + 2 * (Mx / (1 - Real.exp (-δ)) * (a + a + 3 * δ / 2))
      + (Real.pi + Real.log 4) / 2 * (autocorr (fun w => polePiece φ (a - w)) 0 + autocorr (polePiece φ) 0),
    fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.log x + (a + δ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (a + a + 2 * δ) := ⟨_, rfl⟩
  rw [← hw]
  have hSa : a < S := by rw [hS]; linarith
  have hw1 : 1 < w := by rw [hw, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hw0 : 0 < w := by linarith
  have hD0 : 0 < w * x := mul_pos hw0 hx0
  have h1D : 1 ≤ w * x := by nlinarith
  have hlogD : Real.log (w * x) = S + a + δ := by
    rw [Real.log_mul hw0.ne' hx0.ne', hw, Real.log_exp, hS]
    ring
  have hexpB : Real.exp (S + a + δ) = w * x := by rw [← hlogD, Real.exp_log hD0]
  have hlvlD : Real.exp (S + a) ≤ w * x := by
    rw [← hexpB]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlvl1 : 1 < Real.exp (S + a) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have ha2 : a < Real.log 2 := by linarith
  -- positivity at the mirror window, and the bound against the form of `ℚ`
  have hwin := isWindow_mirrorWin hp ha hSa
  have hpm := poleMoment_mirrorWin hφ ha hSa
  have h0 : 0 ≤ weilFormK (Real.exp (S + a)) (mirrorWin a S (polePiece φ)) := hpos _ hlvl1 _ hwin hpm
  have hU := weilFormK_le_of_poleFree hwin hpm
  rw [integral_sq_eq_autocorr, autocorr_mirrorWin_zero hp ha hSa] at hU
  -- the form of `ℚ` on the mirror window
  have hsh : weilS (mirrorWin a S (polePiece φ))
      = weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w) :=
    weilS_shift (isBump_twoPiece hp ha hSa) _
  have hsp := weilS_shift hp S
  have hSB : weilSB (fun w => polePiece φ (a - w)) (shift S (polePiece φ))
      = (weilS (fun w => polePiece φ (a - w) + shift S (polePiece φ) w)
          - weilS (fun w => polePiece φ (a - w)) - weilS (shift S (polePiece φ))) / 2 := rfl
  have hWF := weilS_eq_weilForm (Real.exp_pos (S + a)) hwin
  have hfar := weilSB_far_eq hr hp ha ha hδ hx
  rw [← hS, ← hw] at hfar
  have hτ := abs_le.mp (abs_tau_le (a := a) (b := a) (X := X) hδ (by linarith) hM hx S)
  -- the two prime combs
  have hc1 := comb_mirrorWin (fun _ => (1 : ℝ)) hp ha ha2 hSa hlvlD
  simp only [mul_one] at hc1
  have hpc : primeComb (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * Λ k := hc1
  have hpcχ : primeCombChi (Real.exp (S + a)) (mirrorWin a S (polePiece φ))
      = ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi4 k) :=
    comb_mirrorWin chi4 hp ha ha2 hSa hlvlD
  -- Abel summation and the change of variable
  have hFkD : Fk X S (w * x) = 0 := by
    unfold Fk
    rw [hlogD, hXr _ (by linarith), mul_zero]
  have hFk1 : Fk X S 1 = 0 := by
    unfold Fk
    rw [Real.log_one, zero_sub, hXl _ (by linarith), mul_zero]
  have hdF : ∀ t ∈ Icc (1 : ℝ) (w * x), HasDerivAt (Fk X S) (Fk' X X' S t) t :=
    fun t ht => hasDerivAt_Fk hXd S (lt_of_lt_of_le one_pos ht.1)
  have hcF : ContinuousOn (Fk' X X' S) (Icc (1 : ℝ) (w * x)) :=
    (continuousOn_Fk' hXc hX'c S).mono (fun t ht => lt_of_lt_of_le one_pos ht.1)
  have hbridge := sum_vonMangoldt_sub_integral_of_hasDerivAt (Fk X S) (Fk' X X' S) h1D hdF hcF
    (measurable_Fk' hXc hX'c S) hFk1 hFkD
  have hbridgeχ : ∑ k ∈ Finset.Icc 1 ⌊w * x⌋₊, Fk X S k * (Λ k * chi4 k)
      = -∫ t in (1 : ℝ)..(w * x), psiChi t * Fk' X X' S t :=
    sum_weight_eq_neg_integral (fun k => Λ k * chi4 k) (by simp) (Fk X S) (Fk' X X' S) h1D hdF hcF hFkD
  have hcv := integral_errP_Fk'_eq hXc hX'c (c := a + δ) (w := w) hx hw1 hz
  have hcvχ := integral_gen_Fk'_eq psiChi measurable_psiChi (fun t ht => abs_psiChi_le ht) hXc hX'c
    (c := a + δ) (w := w) hx hw1 hz
  rw [← hS] at hcv hcvχ
  have hdχ : dilAvgChi (kap X X' (a + δ)) w x = ∫ U in (1 : ℝ)..w, psiChi (x * U) * kap X X' (a + δ) U := rfl
  rw [← hdχ] at hcvχ
  have hpole := integral_pole_eq hXc S (S + a + δ)
  rw [hexpB, integral_pole_mirror_eq_zero hφ hSa (by linarith)] at hpole
  linarith [hτ.1, hτ.2]

end RH.OneSided

#print axioms RH.OneSided.sum_weight_eq_neg_integral
#print axioms RH.OneSided.weilFormK_le_of_poleFree
#print axioms RH.OneSided.comb_mirrorWin
#print axioms RH.OneSided.pfK_far_bound
