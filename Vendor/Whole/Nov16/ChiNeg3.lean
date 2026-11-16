-- VENDORED from intake/raw/plans_2026-11-16/eisenstein_criterion/ChiNeg3.lean@ee90ad50 (whole file, sealed as it is; source sha256 9ca8d20b78187791f98fc9964a71a1ee5815386005d4cca18b4e0b75a1e833ff): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-16). `χ₋₃` in the general file `ChiGen`: Mathlib's quadratic character of `ZMod 3`
-- (`RH.PhotonSector.chiNeg3`, the character of the record's `L(η₀) = ζ · L(·, χ₋₃)`) has the real values `RH.EisChain.chi3`,
-- and the partial sums of `χ₋₃` are `1` for `n ≡ 1 (mod 3)` and `0` otherwise; hence `L(t, χ₋₃) ≠ 0` at every real `t > 0`.
-- Compile with `test.sh`. Intake only: not built, not in the DAG.
import Vendor.Whole.Nov16.ChiGen
import Definitions.Def_U63_EisensteinChain
import Vendor.Nov12.EisensteinChain
import Theorems.Thm_RH_EisChain_archKernelChi3_sub_archKernel
import Theorems.Thm_RH_EisChain_chi3_two
import Theorems.Thm_RH_EisChain_weightE_nonneg
import Theorems.Thm_RH_EisChain_primeCombChi3_eq_of_le
import Theorems.Thm_RH_EisChain_weilFormE_eq_of_le
import Theorems.Thm_RH_EisChain_isWindow_mono
import Theorems.Thm_RH_EisChain_pfLevelE_mono
import Theorems.Thm_RH_EisChain_combs_two
import Theorems.Thm_RH_EisChain_weilFormE_two_ge
import Theorems.Thm_RH_EisChain_gapE_le_two
import Theorems.Thm_RH_EisChain_pfLevelE_le_two
import Theorems.Thm_RH_EisChain_combs_three_cancel
import Theorems.Thm_RH_EisChain_thesisRH_of_pfLevelE
import Theorems.Thm_RH_EisChain_riemannHypothesis_of_pfLevelE
import Theorems.Thm_RH_EisChain_riemannHypothesis_of_pfLevelE_ge_three
import Theorems.Thm_RH_EisChain_riemannHypothesis_of_Leta0_ne_zero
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
import Theorems.Thm_RH_PhotonSector_chiNeg3_ne_one

set_option autoImplicit false
noncomputable section

namespace RH.EisCriterion

open RH.ChiGen RH.PhotonSector RH.EisChain

lemma chi3_ofReal (n : ℕ) : ((chi3 n : ℝ) : ℂ) = chiNeg3 (n : ZMod 3) := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have h0 : quadraticChar (ZMod 3) 0 = 0 := by decide
  have h1 : quadraticChar (ZMod 3) 1 = 1 := by decide
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by decide
  simp only [chiNeg3, MulChar.ringHomComp_apply]
  rw [hmod]
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · rw [h]
    simp [chi3, h, h0]
  · rw [h]
    simp [chi3, h, h1]
  · rw [h]
    simp [chi3, h, h2]

lemma abs_chi3_le (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

lemma sum_chi3_eq (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, chi3 k = if n % 3 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    unfold chi3
    have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3 with h | h | h
    · have h1 : (n + 1) % 3 = 1 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 3 = 2 := by omega
      simp [h, h1]
    · have h1 : (n + 1) % 3 = 0 := by omega
      simp [h, h1]

lemma sum_chi3_nonneg (n : ℕ) : 0 ≤ ∑ k ∈ Finset.Icc 1 n, chi3 k := by
  rw [sum_chi3_eq]
  split_ifs <;> norm_num

lemma sum_chi3_le_one (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, chi3 k ≤ 1 := by
  rw [sum_chi3_eq]
  split_ifs <;> norm_num

/-- **`L(t, χ₋₃) ≠ 0` at every real `t > 0`.**
Proof path: the real non-vanishing of `L(η₀) = ζ · L(·, χ₋₃)` right of `½` that Landau's theorem needs on the `ℚ(√−3)`
route's one-sided door; `ChiGen.LFunction_ne_zero_of_real` with partial sums `0` or `1`. -/
theorem LFunction_chiNeg3_ne_zero_of_real {t : ℝ} (ht : 0 < t) :
    DirichletCharacter.LFunction chiNeg3 (t : ℂ) ≠ 0 :=
  LFunction_ne_zero_of_real chiNeg3 chiNeg3_ne_one chi3 chi3_ofReal sum_chi3_nonneg sum_chi3_le_one
    (by simp [chi3]) ht

end RH.EisCriterion

#print axioms RH.EisCriterion.chi3_ofReal
#print axioms RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real
