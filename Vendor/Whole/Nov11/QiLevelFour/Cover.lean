-- MOVED from intake/raw/plans_2026-11-11/qi_level_four/Cover.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. PFLevelK 4: the four region facts from the 124 kernel-checked chunks (`chunks/`, built by
-- `build_chunks.sh`), and the assembly `CoverCore.pfLevelK_four_of_regions`.
import Vendor.Whole.Nov11.CoverCore
import Vendor.Nov11.QiChain import Definitions.Def_U63_QiChain import Theorems.Thm_RH_QiChain_gapK_three import Theorems.Thm_RH_QiChain_thesisRH_of_pfLevelK import Theorems.Thm_RH_QiChain_pfLevelK_three import Theorems.Thm_RH_QiChain_primeCombChi_eq_of_le import Theorems.Thm_RH_QiChain_weilFormK_eq_of_le import Theorems.Thm_RH_QiChain_pfLevelK_succ_of_K3 import Theorems.Thm_RH_QiChain_abs_autocorr_le import Theorems.Thm_RH_QiChain_pfLevelK_mono import Theorems.Thm_RH_QiChain_pfLevelK_of_gapK import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK import Theorems.Thm_RH_QiChain_primeComb_three import Theorems.Thm_RH_QiChain_weilFormK_three_ge import Theorems.Thm_RH_QiChain_integrable_sq_window import Theorems.Thm_RH_QiChain_riemannHypothesis_of_pfLevelK_ge_four import Definitions.Def_U63_DedekindGaussian import Theorems.Thm_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_two import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero import Theorems.Thm_RH_Plans_DedekindGaussian_primeCombChi_three import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_cases import Theorems.Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel import Theorems.Thm_RH_Plans_DedekindGaussian_re_cot_quarter import Theorems.Thm_RH_Plans_DedekindGaussian_weilFormK_three import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_three import Theorems.Thm_RH_Plans_DedekindGaussian_weightK_nonneg import Theorems.Thm_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_0
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_1
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_2
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_3
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_4
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_5
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_6
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_7
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_8
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_9
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_10
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_11
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_12
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_13
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_14
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_15
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_16
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_17
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_18
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_19
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_20
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_21
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_22
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_23
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_24
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_25
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_26
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_27
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_28
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_29
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_30
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_0_31
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_0
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_1
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_2
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_3
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_4
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_5
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_6
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_7
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_8
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_9
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_10
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_11
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_12
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_13
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_14
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_15
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_16
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_17
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_18
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_19
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_20
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_21
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_22
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_23
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_24
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_25
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_26
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_27
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_28
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_29
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_30
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_31
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_32
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_33
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_34
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_35
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_36
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_37
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_38
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_39
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_40
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_41
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_42
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_43
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_44
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_45
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_46
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_1_47
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_0
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_1
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_2
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_3
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_4
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_5
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_6
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_7
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_8
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_9
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_10
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_11
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_12
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_13
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_14
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_15
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_16
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_17
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_18
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_19
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_20
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_21
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_22
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_2_23
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_0
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_1
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_2
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_3
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_4
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_5
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_6
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_7
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_8
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_9
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_10
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_11
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_12
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_13
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_14
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_15
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_16
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_17
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_18
import Vendor.Whole.Nov11.QiLevelFour.QiChunk_3_19

set_option autoImplicit false

namespace RH.QiCheck

open RH.Plans.DedekindGaussian

/-- A chunk's 4 checks give the check of each of its pieces. -/
theorem of_chunk {lo h : ℚ} {j : ℕ}
    (hc : (List.range 4).all (fun k => checkPiece (lo + ((4 * j + k : ℕ) : ℚ) * h, lo + ((4 * j + k + 1 : ℕ) : ℚ) * h))
      = true) (i : ℕ) (hj : i / 4 = j) : checkPiece (lo + (i : ℚ) * h, lo + ((i : ℚ) + 1) * h) = true := by
  have hk := List.all_eq_true.mp hc (i % 4) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hi : 4 * j + i % 4 = i := by rw [← hj]; exact Nat.div_add_mod i 4
  rw [hi] at hk
  simpa [Nat.cast_add, Nat.cast_one] using hk

/-- Region 0: the 128 pieces `[0 + i·1 / 128, 0 + (i+1)·1 / 128]`, from 32 kernel-checked chunks. -/
theorem region0 : ∀ i : ℕ, i < 128 → checkPiece ((0 : ℚ) + (i : ℚ) * (1 / 128), (0 : ℚ) + ((i : ℚ) + 1) * (1 / 128)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 4 = j := ⟨_, rfl⟩
  have hjc : j < 32 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r0_c0 i hj | exact of_chunk Chunks.r0_c1 i hj | exact of_chunk Chunks.r0_c2 i hj | exact of_chunk Chunks.r0_c3 i hj | exact of_chunk Chunks.r0_c4 i hj | exact of_chunk Chunks.r0_c5 i hj | exact of_chunk Chunks.r0_c6 i hj | exact of_chunk Chunks.r0_c7 i hj | exact of_chunk Chunks.r0_c8 i hj | exact of_chunk Chunks.r0_c9 i hj | exact of_chunk Chunks.r0_c10 i hj | exact of_chunk Chunks.r0_c11 i hj | exact of_chunk Chunks.r0_c12 i hj | exact of_chunk Chunks.r0_c13 i hj | exact of_chunk Chunks.r0_c14 i hj | exact of_chunk Chunks.r0_c15 i hj | exact of_chunk Chunks.r0_c16 i hj | exact of_chunk Chunks.r0_c17 i hj | exact of_chunk Chunks.r0_c18 i hj | exact of_chunk Chunks.r0_c19 i hj | exact of_chunk Chunks.r0_c20 i hj | exact of_chunk Chunks.r0_c21 i hj | exact of_chunk Chunks.r0_c22 i hj | exact of_chunk Chunks.r0_c23 i hj | exact of_chunk Chunks.r0_c24 i hj | exact of_chunk Chunks.r0_c25 i hj | exact of_chunk Chunks.r0_c26 i hj | exact of_chunk Chunks.r0_c27 i hj | exact of_chunk Chunks.r0_c28 i hj | exact of_chunk Chunks.r0_c29 i hj | exact of_chunk Chunks.r0_c30 i hj | exact of_chunk Chunks.r0_c31 i hj

/-- Region 1: the 192 pieces `[1 + i·1 / 64, 1 + (i+1)·1 / 64]`, from 48 kernel-checked chunks. -/
theorem region1 : ∀ i : ℕ, i < 192 → checkPiece ((1 : ℚ) + (i : ℚ) * (1 / 64), (1 : ℚ) + ((i : ℚ) + 1) * (1 / 64)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 4 = j := ⟨_, rfl⟩
  have hjc : j < 48 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r1_c0 i hj | exact of_chunk Chunks.r1_c1 i hj | exact of_chunk Chunks.r1_c2 i hj | exact of_chunk Chunks.r1_c3 i hj | exact of_chunk Chunks.r1_c4 i hj | exact of_chunk Chunks.r1_c5 i hj | exact of_chunk Chunks.r1_c6 i hj | exact of_chunk Chunks.r1_c7 i hj | exact of_chunk Chunks.r1_c8 i hj | exact of_chunk Chunks.r1_c9 i hj | exact of_chunk Chunks.r1_c10 i hj | exact of_chunk Chunks.r1_c11 i hj | exact of_chunk Chunks.r1_c12 i hj | exact of_chunk Chunks.r1_c13 i hj | exact of_chunk Chunks.r1_c14 i hj | exact of_chunk Chunks.r1_c15 i hj | exact of_chunk Chunks.r1_c16 i hj | exact of_chunk Chunks.r1_c17 i hj | exact of_chunk Chunks.r1_c18 i hj | exact of_chunk Chunks.r1_c19 i hj | exact of_chunk Chunks.r1_c20 i hj | exact of_chunk Chunks.r1_c21 i hj | exact of_chunk Chunks.r1_c22 i hj | exact of_chunk Chunks.r1_c23 i hj | exact of_chunk Chunks.r1_c24 i hj | exact of_chunk Chunks.r1_c25 i hj | exact of_chunk Chunks.r1_c26 i hj | exact of_chunk Chunks.r1_c27 i hj | exact of_chunk Chunks.r1_c28 i hj | exact of_chunk Chunks.r1_c29 i hj | exact of_chunk Chunks.r1_c30 i hj | exact of_chunk Chunks.r1_c31 i hj | exact of_chunk Chunks.r1_c32 i hj | exact of_chunk Chunks.r1_c33 i hj | exact of_chunk Chunks.r1_c34 i hj | exact of_chunk Chunks.r1_c35 i hj | exact of_chunk Chunks.r1_c36 i hj | exact of_chunk Chunks.r1_c37 i hj | exact of_chunk Chunks.r1_c38 i hj | exact of_chunk Chunks.r1_c39 i hj | exact of_chunk Chunks.r1_c40 i hj | exact of_chunk Chunks.r1_c41 i hj | exact of_chunk Chunks.r1_c42 i hj | exact of_chunk Chunks.r1_c43 i hj | exact of_chunk Chunks.r1_c44 i hj | exact of_chunk Chunks.r1_c45 i hj | exact of_chunk Chunks.r1_c46 i hj | exact of_chunk Chunks.r1_c47 i hj

/-- Region 2: the 96 pieces `[4 + i·1 / 16, 4 + (i+1)·1 / 16]`, from 24 kernel-checked chunks. -/
theorem region2 : ∀ i : ℕ, i < 96 → checkPiece ((4 : ℚ) + (i : ℚ) * (1 / 16), (4 : ℚ) + ((i : ℚ) + 1) * (1 / 16)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 4 = j := ⟨_, rfl⟩
  have hjc : j < 24 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r2_c0 i hj | exact of_chunk Chunks.r2_c1 i hj | exact of_chunk Chunks.r2_c2 i hj | exact of_chunk Chunks.r2_c3 i hj | exact of_chunk Chunks.r2_c4 i hj | exact of_chunk Chunks.r2_c5 i hj | exact of_chunk Chunks.r2_c6 i hj | exact of_chunk Chunks.r2_c7 i hj | exact of_chunk Chunks.r2_c8 i hj | exact of_chunk Chunks.r2_c9 i hj | exact of_chunk Chunks.r2_c10 i hj | exact of_chunk Chunks.r2_c11 i hj | exact of_chunk Chunks.r2_c12 i hj | exact of_chunk Chunks.r2_c13 i hj | exact of_chunk Chunks.r2_c14 i hj | exact of_chunk Chunks.r2_c15 i hj | exact of_chunk Chunks.r2_c16 i hj | exact of_chunk Chunks.r2_c17 i hj | exact of_chunk Chunks.r2_c18 i hj | exact of_chunk Chunks.r2_c19 i hj | exact of_chunk Chunks.r2_c20 i hj | exact of_chunk Chunks.r2_c21 i hj | exact of_chunk Chunks.r2_c22 i hj | exact of_chunk Chunks.r2_c23 i hj

/-- Region 3: the 80 pieces `[10 + i·1 / 8, 10 + (i+1)·1 / 8]`, from 20 kernel-checked chunks. -/
theorem region3 : ∀ i : ℕ, i < 80 → checkPiece ((10 : ℚ) + (i : ℚ) * (1 / 8), (10 : ℚ) + ((i : ℚ) + 1) * (1 / 8)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 4 = j := ⟨_, rfl⟩
  have hjc : j < 20 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r3_c0 i hj | exact of_chunk Chunks.r3_c1 i hj | exact of_chunk Chunks.r3_c2 i hj | exact of_chunk Chunks.r3_c3 i hj | exact of_chunk Chunks.r3_c4 i hj | exact of_chunk Chunks.r3_c5 i hj | exact of_chunk Chunks.r3_c6 i hj | exact of_chunk Chunks.r3_c7 i hj | exact of_chunk Chunks.r3_c8 i hj | exact of_chunk Chunks.r3_c9 i hj | exact of_chunk Chunks.r3_c10 i hj | exact of_chunk Chunks.r3_c11 i hj | exact of_chunk Chunks.r3_c12 i hj | exact of_chunk Chunks.r3_c13 i hj | exact of_chunk Chunks.r3_c14 i hj | exact of_chunk Chunks.r3_c15 i hj | exact of_chunk Chunks.r3_c16 i hj | exact of_chunk Chunks.r3_c17 i hj | exact of_chunk Chunks.r3_c18 i hj | exact of_chunk Chunks.r3_c19 i hj

/-- **`PFLevelK 4`**: photon-free positivity of the `ℚ(i)` form at level 4, unconditionally. -/
theorem pfLevelK_four : PFLevelK 4 := pfLevelK_four_of_regions region0 region1 region2 region3

/-- **The `ℚ(i)` door from level 5.** Levels 3 and 4 are proved, so `WeilCriterionK` and `PFLevelK n` at every integer
`n ≥ 5` give Mathlib's RH. -/
theorem riemannHypothesis_of_pfLevelK_ge_five (hW : RH.QiChain.WeilCriterionK) (hPF : ∀ n : ℕ, 5 ≤ n → PFLevelK n) :
    _root_.RiemannHypothesis :=
  RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four hW fun n hn => by
    rcases Nat.lt_or_ge n 5 with h | h
    · have : n = 4 := by omega
      subst this; exact_mod_cast pfLevelK_four
    · exact hPF n h

end RH.QiCheck

#print axioms RH.QiCheck.region0
#print axioms RH.QiCheck.region1
#print axioms RH.QiCheck.region2
#print axioms RH.QiCheck.region3
#print axioms RH.QiCheck.pfLevelK_four
#print axioms RH.QiCheck.riemannHypothesis_of_pfLevelK_ge_five
