import CarryEigenvectorCore

/-!
# V229 eigen-relation at the 14 orbit representatives (`decide +kernel`)
-/

namespace DesertOctavian.V229

open DesertOctavian

theorem repQ_0 : K1V (repsV.getD 0 oneV) = 40 * PsiV (repsV.getD 0 oneV) := by
  decide +kernel

theorem repQ_1 : K1V (repsV.getD 1 oneV) = 40 * PsiV (repsV.getD 1 oneV) := by
  decide +kernel

theorem repQ_2 : K1V (repsV.getD 2 oneV) = 40 * PsiV (repsV.getD 2 oneV) := by
  decide +kernel

theorem repQ_3 : K1V (repsV.getD 3 oneV) = 40 * PsiV (repsV.getD 3 oneV) := by
  decide +kernel

theorem repQ_4 : K1V (repsV.getD 4 oneV) = 40 * PsiV (repsV.getD 4 oneV) := by
  decide +kernel

theorem repQ_5 : K1V (repsV.getD 5 oneV) = 40 * PsiV (repsV.getD 5 oneV) := by
  decide +kernel

theorem repQ_6 : K1V (repsV.getD 6 oneV) = 40 * PsiV (repsV.getD 6 oneV) := by
  decide +kernel

theorem repQ_7 : K1V (repsV.getD 7 oneV) = 40 * PsiV (repsV.getD 7 oneV) := by
  decide +kernel

theorem repQ_8 : K1V (repsV.getD 8 oneV) = 40 * PsiV (repsV.getD 8 oneV) := by
  decide +kernel

theorem repQ_9 : K1V (repsV.getD 9 oneV) = 40 * PsiV (repsV.getD 9 oneV) := by
  decide +kernel

theorem repQ_10 : K1V (repsV.getD 10 oneV) = 40 * PsiV (repsV.getD 10 oneV) := by
  decide +kernel

theorem repQ_11 : K1V (repsV.getD 11 oneV) = 40 * PsiV (repsV.getD 11 oneV) := by
  decide +kernel

theorem repQ_12 : K1V (repsV.getD 12 oneV) = 40 * PsiV (repsV.getD 12 oneV) := by
  decide +kernel

theorem repQ_13 : K1V (repsV.getD 13 oneV) = 40 * PsiV (repsV.getD 13 oneV) := by
  decide +kernel

theorem reps_im : ∀ r < repsV.length, (repsV.getD r oneV).a0 = 0 → r = 6 ∨ r = 7 := by
  decide +kernel

theorem repA_im : IsIm5 (repsV.getD 6 oneV).toVec := by
  rw [isIm5_iff, ← nV_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem repB_im : IsIm5 (repsV.getD 7 oneV).toVec := by
  rw [isIm5_iff, ← nV_eq]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem repA_split : Hsplit (repsV.getD 6 oneV).toVec := (HV_iff _).1 (by decide +kernel)

theorem repB_nsplit : ¬ Hsplit (repsV.getD 7 oneV).toVec := by
  intro h
  have h1 := (HV_iff _).2 h
  have h2 : HV (repsV.getD 7 oneV) = false := by decide +kernel
  rw [h1] at h2
  exact absurd h2 (by decide)

end DesertOctavian.V229
