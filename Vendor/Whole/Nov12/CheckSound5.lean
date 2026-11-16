-- VENDORED from intake/raw/plans_2026-11-12/qi_level_five/CheckSound5.lean@e643e325 (whole file, sealed as it is; source sha256 b994ed547c8b625d3b2759d71a9c41a27f655975ec84ef1e2d826883d99a4519): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Soundness of the PFLevelK 5 checker: if a piece passes `checkPiece5`, the level-5 certificate function
-- is positive on it. Level 4's `CheckSound` (`RH.QiCheck`) supplies the interval lemmas, `cosSin_mem`, `kLow_le`,
-- `exp_le_expUp`, `list_bound` and the parts `partK_le`, `partL4_le`, `partC1_le`, `encCS4_mem`; this file adds the
-- sharper sech part, `−W log 2 cos(τ log 4)`, the photon at `log 5`, the 14-term cosine part and `piece_sound5`.
import Vendor.Whole.Nov11.CheckSound
import Vendor.Nov12.CheckComp5
import Vendor.Nov11.CheckComp
import Definitions.Def_U63_Lift5
import Vendor.Nov12.Lift5
import Theorems.Thm_RH_QiLift5_log_five_eq
import Theorems.Thm_RH_QiLift5_log_five_bounds
import Theorems.Thm_RH_QiLift5_sqrt_five_mul_self
import Theorems.Thm_RH_QiLift5_sqrt_five_pos
import Theorems.Thm_RH_QiLift5_photonK_five
import Theorems.Thm_RH_QiLift5_KQ5_eq
import Theorems.Thm_RH_QiLift5_certC_photon
import Theorems.Thm_RH_QiLift5_certS_far
import Theorems.Thm_RH_QiLift5_certD_sum_abs
import Theorems.Thm_RH_QiLift5_certCp_abs
import Theorems.Thm_RH_QiLift5_lift_tail5
import Theorems.Thm_RH_QiLift5_cert_lift_tail5
import Definitions.Def_U63_LevelFive
import Vendor.Nov12.LevelFive
import Theorems.Thm_RH_QiLevelFive_chi4_five
import Theorems.Thm_RH_QiLevelFive_vonMangoldt_four
import Theorems.Thm_RH_QiLevelFive_primeCombK_five
import Theorems.Thm_RH_QiLevelFive_weilFormK_eq_QK5
import Theorems.Thm_RH_QiLevelFive_weilFormK_five
import Theorems.Thm_RH_QiLevelFive_pfLevelK_five_iff
import Theorems.Thm_RH_QiLevelFive_integrableOn_sq_KQ_gen
import Theorems.Thm_RH_QiLevelFive_QK_eq_spectral_gen
import Theorems.Thm_RH_QiLevelFive_integrableOn_sq_KQ5
import Theorems.Thm_RH_QiLevelFive_QK5_eq_spectral
import Theorems.Thm_RH_QiLevelFive_pfLevelK_five_of_magicW
import Definitions.Def_U63_LevelFour
import Vendor.Nov11.LevelFour
import Theorems.Thm_RH_QiLevelFour_chi4_four
import Theorems.Thm_RH_QiLevelFour_primeCombK_four
import Theorems.Thm_RH_QiLevelFour_primeCombK_three
import Theorems.Thm_RH_QiLevelFour_weilFormK_eq_QK
import Theorems.Thm_RH_QiLevelFour_weilFormK_four
import Theorems.Thm_RH_QiLevelFour_weilFormK_three_eq
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_iff
import Theorems.Thm_RH_QiLevelFour_QK_eq_spectral
import Theorems.Thm_RH_QiLevelFour_integrableOn_sq_KQ
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_of_magic
import Theorems.Thm_RH_QiLevelFour_pfLevelK_four_of_magicW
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
import Definitions.Def_U63_Lift
import Vendor.Nov11.Lift
import Theorems.Thm_RH_QiLift_photonK_closed
import Theorems.Thm_RH_QiLift_photonK_four
import Theorems.Thm_RH_QiLift_KQ_eq
import Theorems.Thm_RH_QiLift_log_two_bounds
import Theorems.Thm_RH_QiLift_log_four_eq
import Theorems.Thm_RH_QiLift_sqrt_two_lt
import Theorems.Thm_RH_QiLift_certS_far
import Theorems.Thm_RH_QiLift_certD_sum_abs
import Theorems.Thm_RH_QiLift_certC_abs
import Theorems.Thm_RH_QiLift_lift_tail
import Theorems.Thm_RH_QiLift_cert_lift_tail

set_option autoImplicit false

namespace RH.QiCheck5

open RH.QiCheck

/-- The level-5 certificate function with the kernel and the photon kernel written out (`KQ5_eq`, `certC_photon`). -/
noncomputable def Fexp5 (τ : ℝ) : ℝ :=
  (τ ^ 2 + 1 / 4) ^ 2 * (2 * RH.Thesis.archKernel τ + Real.pi / Real.cosh (Real.pi * τ) + Real.log 4
      - Real.sqrt 2 * Real.log 2 * Real.cos (τ * Real.log 2) - Real.log 2 * Real.cos (τ * Real.log 4))
    + (cCp : ℝ) * (τ ^ 2 + 1 / 4) * (Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5))
    + (cDS5.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum

theorem log5_mem : mem (Real.log 5) (LOG5L, LOG5H) := by
  unfold mem LOG5L LOG5H
  have h := RH.QiLift5.log_five_bounds
  push_cast; exact ⟨h.1.le, h.2.le⟩

theorem log5_close : |Real.log 5 - ((LOG5M : ℚ) : ℝ)| ≤ 2 / 10 ^ 9 := by
  unfold LOG5M
  have h := RH.QiLift5.log_five_bounds
  push_cast; norm_num at h ⊢
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem cDS5_s : ∀ ds ∈ cDS5, 0 ≤ ds.2 ∧ ds.2 ≤ 4804719 / 500000 := by
  intro ds hds
  simp only [cDS5, cD5, cS5, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hds
  rcases hds with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

section parts5
variable {a b : ℚ} {τ : ℝ} (ha0 : 0 ≤ a) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ (b : ℝ))
include ha0 haτ hτb

/-- The sech part with `cosh x ≤ (eˣ + 1/(1 + x + x²/2))/2`. -/
theorem partSech5_le : ((partSech5 a b : ℚ) : ℝ) ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) := by
  have hW := W_mem ha0 haτ hτb
  unfold mem at hW
  have hτ0 : (0 : ℝ) ≤ τ := le_trans (by exact_mod_cast ha0) haτ
  have hpos : 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) :=
    mul_nonneg (by positivity) (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)
  unfold partSech5
  split_ifs with hc
  · obtain ⟨hb2, hg⟩ := hc
    have hE := exp_le_expUp hg
    have hpiL : ((PIL : ℚ) : ℝ) ≤ Real.pi := by
      unfold PIL; have := Real.pi_gt_d6; push_cast; norm_num at this ⊢; linarith
    have hpiH : Real.pi ≤ ((PIH : ℚ) : ℝ) := by
      unfold PIH; have := Real.pi_lt_d6; push_cast; norm_num at this ⊢; linarith
    set y : ℝ := ((PIH * b : ℚ) : ℝ) with hy
    have hx0 : (0 : ℝ) ≤ y := by
      rw [hy]; push_cast; exact mul_nonneg (le_trans Real.pi_pos.le hpiH) (le_trans hτ0 hτb)
    have hcosh1 : Real.cosh (Real.pi * τ) ≤ Real.cosh y := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg Real.pi_pos.le hτ0), abs_of_nonneg hx0, hy]
      push_cast
      exact mul_le_mul hpiH hτb hτ0 (le_trans Real.pi_pos.le hpiH)
    have hq : 0 < 1 + y + y ^ 2 / 2 := by positivity
    have hqe : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hx0
    have hneg : Real.exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hq hqe
    have hcosh2 : Real.cosh y ≤ (Real.exp y + 1 / (1 + y + y ^ 2 / 2)) / 2 := by
      rw [Real.cosh_eq]; linarith
    have hcast : (((expUp (PIH * b) + 1 / (1 + PIH * b + (PIH * b) ^ 2 / 2)) / 2 : ℚ) : ℝ)
        = (((expUp (PIH * b) : ℚ) : ℝ) + 1 / (1 + y + y ^ 2 / 2)) / 2 := by
      rw [hy]; push_cast; ring
    have hden : 0 < (((expUp (PIH * b) + 1 / (1 + PIH * b + (PIH * b) ^ 2 / 2)) / 2 : ℚ) : ℝ) := by
      rw [hcast]; have := Real.exp_pos y; have : 0 < 1 / (1 + y + y ^ 2 / 2) := by positivity
      linarith
    have hval : ((PIL / ((expUp (PIH * b) + 1 / (1 + PIH * b + (PIH * b) ^ 2 / 2)) / 2) : ℚ) : ℝ)
        ≤ Real.pi / Real.cosh (Real.pi * τ) := by
      rw [Rat.cast_div, hcast]
      apply div_le_div₀ Real.pi_pos.le hpiL (Real.cosh_pos _)
      linarith
    have hdn := dn_le_real hval
    have hWa : (0 : ℝ) ≤ (Wq a : ℚ) := by unfold Wq; push_cast; positivity
    have hsech0 : 0 ≤ Real.pi / Real.cosh (Real.pi * τ) := div_nonneg Real.pi_pos.le (Real.cosh_pos _).le
    push_cast
    set D := ((dn (PIL / ((expUp (PIH * b) + 1 / (1 + PIH * b + (PIH * b) ^ 2 / 2)) / 2)) : ℚ) : ℝ) with hD
    rcases le_total 0 D with h | h
    · calc ((Wq a : ℚ) : ℝ) * D ≤ (τ ^ 2 + 1 / 4) ^ 2 * D := mul_le_mul_of_nonneg_right hW.1 h
        _ ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) := mul_le_mul_of_nonneg_left hdn (by positivity)
    · nlinarith
  · push_cast; exact hpos

theorem partC4_le : ((partC4 a b : ℚ) : ℝ) ≤ -((τ ^ 2 + 1 / 4) ^ 2 * (Real.log 2 * Real.cos (τ * Real.log 4))) := by
  have h := imul_mem (imul_mem log2_mem (W_mem ha0 haτ hτb)) (encCS4_mem ha0 haτ hτb).1
  unfold mem at h
  unfold partC4
  push_cast
  have e : Real.log 2 * (τ ^ 2 + 1 / 4) ^ 2 * Real.cos (τ * Real.log 4)
      = (τ ^ 2 + 1 / 4) ^ 2 * (Real.log 2 * Real.cos (τ * Real.log 4)) := by ring
  rw [e] at h
  linarith [h.2]

theorem encCS5_mem : mem (Real.cos (τ * Real.log 5)) (encCS5 a b).1 ∧ mem (Real.sin (τ * Real.log 5)) (encCS5 a b).2 := by
  unfold encCS5
  obtain ⟨hu, ht0⟩ := centre_radius ha0 haτ hτb
  obtain ⟨hc, hs⟩ := cosSin_mem ((a + b) / 2 * LOG5M)
  have hl : ((LOG5L : ℚ) : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ ((LOG5H : ℚ) : ℝ) := log5_mem
  have hlc := log5_close
  set tq : ℚ := (a + b) / 2 with htq
  set rq : ℚ := (b - a) / 2 with hrq
  have hd : |τ * Real.log 5 - ((tq * LOG5M : ℚ) : ℝ)| ≤ ((rq * LOG5H + tq * (2 / 10 ^ 9) : ℚ) : ℝ) := by
    push_cast
    have e : τ * Real.log 5 - (tq : ℝ) * (LOG5M : ℝ) = (τ - tq) * Real.log 5 + tq * (Real.log 5 - LOG5M) := by ring
    rw [e]
    calc |(τ - tq) * Real.log 5 + tq * (Real.log 5 - LOG5M)|
        ≤ |(τ - tq) * Real.log 5| + |(tq : ℝ) * (Real.log 5 - LOG5M)| := abs_add_le _ _
      _ = |τ - tq| * Real.log 5 + tq * |Real.log 5 - LOG5M| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num)), abs_of_nonneg ht0]
      _ ≤ (rq : ℝ) * (LOG5H : ℝ) + tq * (2 / 10 ^ 9) := by
          have hr0 : (0 : ℝ) ≤ rq := le_trans (abs_nonneg _) hu
          have h1 : |τ - tq| * Real.log 5 ≤ (rq : ℝ) * (LOG5H : ℝ) :=
            mul_le_mul hu hl.2 (Real.log_nonneg (by norm_num)) hr0
          have h2 : (tq : ℝ) * |Real.log 5 - LOG5M| ≤ tq * (2 / 10 ^ 9) := mul_le_mul_of_nonneg_left hlc ht0
          linarith
  have hlc' := Real.abs_cos_sub_cos_le (τ * Real.log 5) ((tq * LOG5M : ℚ) : ℝ)
  have hls' := Real.abs_sin_sub_sin_le (τ * Real.log 5) ((tq * LOG5M : ℚ) : ℝ)
  have hca := abs_le.mp (hlc'.trans hd)
  have hsa := abs_le.mp (hls'.trans hd)
  refine ⟨clamp_mem ?_ (Real.neg_one_le_cos _) (Real.cos_le_one _), clamp_mem ?_ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩
  · unfold mem at hc ⊢; push_cast at hc hca ⊢; constructor <;> linarith [hc.1, hc.2, hca.1, hca.2]
  · unfold mem at hs ⊢; push_cast at hs hsa ⊢; constructor <;> linarith [hs.1, hs.2, hsa.1, hsa.2]

theorem partPh5_le : ((partPh5 a b : ℚ) : ℝ)
    ≤ (cCp : ℝ) * (τ ^ 2 + 1 / 4) * (Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5)) := by
  obtain ⟨hc5, hs5⟩ := encCS5_mem ha0 haτ hτb
  have hτm : mem τ (a, b) := ⟨haτ, hτb⟩
  have hts := imul_mem hτm hs5
  have hP : mem (Real.cos (τ * Real.log 5) + 3 * τ * Real.sin (τ * Real.log 5)) (encP5 a b) := by
    unfold encP5 mem
    unfold mem at hc5 hts
    constructor
    · apply dn_le_real; push_cast; linarith [hc5.1, hts.1]
    · apply le_up_real; push_cast; linarith [hc5.2, hts.2]
  have hcm : mem (cCp : ℝ) (cCp, cCp) := ⟨le_refl _, le_refl _⟩
  have h := imul_mem (imul_mem hcm (Q_mem ha0 haτ hτb)) hP
  unfold mem at h
  unfold partPh5
  exact h.1

theorem cosPart5_le (hr : (b - a) / 2 * (4804719 / 500000) ≤ 1) :
    ((cosPart5 ((a + b) / 2) ((b - a) / 2) : ℚ) : ℝ) ≤ (cDS5.map fun ds => (ds.1 : ℝ) * Real.cos (τ * ds.2)).sum := by
  obtain ⟨hu, ht0⟩ := centre_radius ha0 haτ hτb
  set tq : ℚ := (a + b) / 2 with htq
  set rq : ℚ := (b - a) / 2 with hrq
  have hrq0 : (0 : ℚ) ≤ rq := by have := le_trans (abs_nonneg _) hu; exact_mod_cast this
  have hcond : ∀ ds ∈ cDS5, 0 ≤ ds.2 ∧ rq * ds.2 ≤ 1 := by
    intro ds hds
    obtain ⟨h0, h1⟩ := cDS5_s ds hds
    exact ⟨h0, le_trans (mul_le_mul_of_nonneg_left h1 hrq0) hr⟩
  obtain ⟨hL, hX⟩ := list_bound tq rq (τ - tq) hu cDS5 hcond
  have hτ : ∀ ds : ℚ × ℚ, ((tq : ℝ) + (τ - tq)) * ds.2 = τ * ds.2 := fun ds => by ring
  simp only [hτ] at hL
  have hXa := abs_le_max_of_mem hX
  set X := (cDS5.map fun ds => (ds.1 : ℝ) * ds.2 * Real.sin ((tq * ds.2 : ℚ) : ℝ)).sum with hXdef
  have huX : (τ - tq) * X ≤ (rq : ℝ) * |X| := by
    calc (τ - tq) * X ≤ |τ - tq| * |X| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ rq * |X| := mul_le_mul_of_nonneg_right hu (abs_nonneg _)
  have hrX : (rq : ℝ) * |X| ≤ (rq : ℝ) * ((max |(cDS5.map fun ds => (s1f tq ds).1).sum| |(cDS5.map fun ds => (s1f tq ds).2).sum| : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left hXa (by exact_mod_cast hrq0)
  unfold cosPart5
  dsimp only
  have h1 := dn_le_real (le_refl (((cDS5.map (s0f tq)).sum : ℚ) : ℝ))
  have h2 := le_up_real (le_refl (((cDS5.map (corrf tq rq)).sum : ℚ) : ℝ))
  push_cast at h1 h2 hrX hL ⊢
  linarith

end parts5

/-- **One piece.** If a piece passes its check, the level-5 certificate function is positive on it. -/
theorem piece_sound5 (a b : ℚ) (h : checkPiece5 (a, b) = true) (τ : ℝ) (haτ : (a : ℝ) ≤ τ) (hτb : τ ≤ b) :
    0 < Fexp5 τ := by
  unfold checkPiece5 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha0, hab⟩, hb25⟩, hr⟩, hpos⟩ := h
  have hK := partK_le ha0 haτ hτb
  have hS := partSech5_le ha0 haτ hτb
  have hL := partL4_le ha0 haτ hτb
  have hC := partC1_le ha0 haτ hτb
  have hC4 := partC4_le ha0 haτ hτb
  have hP := partPh5_le ha0 haτ hτb
  have hcs := cosPart5_le ha0 haτ hτb hr
  have hpos' : (0 : ℝ) < ((pieceLB5 a b : ℚ) : ℝ) := by exact_mod_cast hpos
  have hsum : ((pieceLB5 a b : ℚ) : ℝ) ≤ Fexp5 τ := by
    unfold pieceLB5 Fexp5
    push_cast at hK hS hL hC hC4 hP hcs ⊢
    nlinarith [hK, hS, hL, hC, hC4, hP, hcs]
  linarith

end RH.QiCheck5

#print axioms RH.QiCheck5.log5_mem
#print axioms RH.QiCheck5.log5_close
#print axioms RH.QiCheck5.cDS5_s
#print axioms RH.QiCheck5.partSech5_le
#print axioms RH.QiCheck5.partC4_le
#print axioms RH.QiCheck5.encCS5_mem
#print axioms RH.QiCheck5.partPh5_le
#print axioms RH.QiCheck5.cosPart5_le
#print axioms RH.QiCheck5.piece_sound5
