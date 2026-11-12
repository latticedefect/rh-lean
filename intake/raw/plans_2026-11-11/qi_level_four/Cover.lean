-- rh-lean's own. PFLevelK 4: the four region facts from the 31 kernel-checked chunks (`chunks/`, built by
-- `build_chunks.sh`), and the assembly `CoverCore.pfLevelK_four_of_regions`.
import CoverCore
import QiChain
import QiChunk_0_0
import QiChunk_0_1
import QiChunk_0_2
import QiChunk_0_3
import QiChunk_0_4
import QiChunk_0_5
import QiChunk_0_6
import QiChunk_0_7
import QiChunk_1_0
import QiChunk_1_1
import QiChunk_1_2
import QiChunk_1_3
import QiChunk_1_4
import QiChunk_1_5
import QiChunk_1_6
import QiChunk_1_7
import QiChunk_1_8
import QiChunk_1_9
import QiChunk_1_10
import QiChunk_1_11
import QiChunk_2_0
import QiChunk_2_1
import QiChunk_2_2
import QiChunk_2_3
import QiChunk_2_4
import QiChunk_2_5
import QiChunk_3_0
import QiChunk_3_1
import QiChunk_3_2
import QiChunk_3_3
import QiChunk_3_4

set_option autoImplicit false

namespace RH.QiCheck

open RH.Plans.DedekindGaussian

/-- A chunk's sixteen checks give the check of each of its pieces. -/
theorem of_chunk {lo h : ℚ} {j : ℕ}
    (hc : (List.range 16).all (fun k => checkPiece (lo + ((16 * j + k : ℕ) : ℚ) * h, lo + ((16 * j + k + 1 : ℕ) : ℚ) * h))
      = true) (i : ℕ) (hj : i / 16 = j) : checkPiece (lo + (i : ℚ) * h, lo + ((i : ℚ) + 1) * h) = true := by
  have hk := List.all_eq_true.mp hc (i % 16) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hi : 16 * j + i % 16 = i := by rw [← hj]; exact Nat.div_add_mod i 16
  rw [hi] at hk
  simpa [Nat.cast_add, Nat.cast_one] using hk

/-- Region 0: the 128 pieces `[0 + i·1 / 128, 0 + (i+1)·1 / 128]`, from 8 kernel-checked chunks. -/
theorem region0 : ∀ i : ℕ, i < 128 → checkPiece ((0 : ℚ) + (i : ℚ) * (1 / 128), (0 : ℚ) + ((i : ℚ) + 1) * (1 / 128)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 16 = j := ⟨_, rfl⟩
  have hjc : j < 8 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r0_c0 i hj | exact of_chunk Chunks.r0_c1 i hj | exact of_chunk Chunks.r0_c2 i hj | exact of_chunk Chunks.r0_c3 i hj | exact of_chunk Chunks.r0_c4 i hj | exact of_chunk Chunks.r0_c5 i hj | exact of_chunk Chunks.r0_c6 i hj | exact of_chunk Chunks.r0_c7 i hj

/-- Region 1: the 192 pieces `[1 + i·1 / 64, 1 + (i+1)·1 / 64]`, from 12 kernel-checked chunks. -/
theorem region1 : ∀ i : ℕ, i < 192 → checkPiece ((1 : ℚ) + (i : ℚ) * (1 / 64), (1 : ℚ) + ((i : ℚ) + 1) * (1 / 64)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 16 = j := ⟨_, rfl⟩
  have hjc : j < 12 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r1_c0 i hj | exact of_chunk Chunks.r1_c1 i hj | exact of_chunk Chunks.r1_c2 i hj | exact of_chunk Chunks.r1_c3 i hj | exact of_chunk Chunks.r1_c4 i hj | exact of_chunk Chunks.r1_c5 i hj | exact of_chunk Chunks.r1_c6 i hj | exact of_chunk Chunks.r1_c7 i hj | exact of_chunk Chunks.r1_c8 i hj | exact of_chunk Chunks.r1_c9 i hj | exact of_chunk Chunks.r1_c10 i hj | exact of_chunk Chunks.r1_c11 i hj

/-- Region 2: the 96 pieces `[4 + i·1 / 16, 4 + (i+1)·1 / 16]`, from 6 kernel-checked chunks. -/
theorem region2 : ∀ i : ℕ, i < 96 → checkPiece ((4 : ℚ) + (i : ℚ) * (1 / 16), (4 : ℚ) + ((i : ℚ) + 1) * (1 / 16)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 16 = j := ⟨_, rfl⟩
  have hjc : j < 6 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r2_c0 i hj | exact of_chunk Chunks.r2_c1 i hj | exact of_chunk Chunks.r2_c2 i hj | exact of_chunk Chunks.r2_c3 i hj | exact of_chunk Chunks.r2_c4 i hj | exact of_chunk Chunks.r2_c5 i hj

/-- Region 3: the 80 pieces `[10 + i·1 / 8, 10 + (i+1)·1 / 8]`, from 5 kernel-checked chunks. -/
theorem region3 : ∀ i : ℕ, i < 80 → checkPiece ((10 : ℚ) + (i : ℚ) * (1 / 8), (10 : ℚ) + ((i : ℚ) + 1) * (1 / 8)) = true := by
  intro i hi
  obtain ⟨j, hj⟩ : ∃ j, i / 16 = j := ⟨_, rfl⟩
  have hjc : j < 5 := by omega
  interval_cases j
  all_goals first | exact of_chunk Chunks.r3_c0 i hj | exact of_chunk Chunks.r3_c1 i hj | exact of_chunk Chunks.r3_c2 i hj | exact of_chunk Chunks.r3_c3 i hj | exact of_chunk Chunks.r3_c4 i hj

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
