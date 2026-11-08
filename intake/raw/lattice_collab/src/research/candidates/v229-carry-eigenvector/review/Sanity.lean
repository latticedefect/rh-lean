import CarryEigenvector

/-! Reviewer sanity checks (V229 review, nonauthor), non-fatal. They restate the TASK
statements verbatim over the original objects, and check non-vacuity: Psi takes the
values -4, 1 and 0 on explicit norm-5 points, and the explicit maps are non-trivial and
preserve the original `latticeProduct`. -/

open DesertOctavian DesertOctavian.V229

/-- TASK (3), verbatim: for EVERY c with latticeN c = 5. -/
example : ∀ c : VecZ, latticeN c = 5 →
    (V228.unitList.map fun u => Psi (latticeProduct u c)).sum = 40 * Psi c :=
  carry_eigenvector

/-- TASK (4), verbatim. -/
example : ∀ c : VecZ, latticeN c = 5 →
    (V228.unitList.map fun u =>
        (V228.unitList.map fun v => Psi (latticeProduct v (latticeProduct u c))).sum).sum -
      240 * (V228.unitList.map fun u => Psi (latticeProduct u c)).sum = -8000 * Psi c :=
  carry_defect

/-- TASK Im5, verbatim (definitional). -/
example (c : VecZ) : IsIm5 c ↔ latticeN c = 5 ∧ physicalVec (latticeVec c) 0 = 0 := Iff.rfl

/-- TASK (2), verbatim (definitional). -/
example (c : VecZ) : Psi c = if c ∈ O6048 then 1 else if c ∈ O1512 then -4 else 0 := rfl

example : V228.unitList.length = 240 := V228.unitList_length

/-- A norm-5 point in the 1512-list: Psi = -4. -/
example : latticeN (repsV.getD 6 oneV).toVec = 5 ∧ Psi (repsV.getD 6 oneV).toVec = -4 := by
  have hA : (repsV.getD 6 oneV).toVec ∈ O1512 := (mem_O1512_iff _).2 ⟨repA_im, repA_split⟩
  have hB : (repsV.getD 6 oneV).toVec ∉ O6048 := O1512_O6048_disjoint hA
  refine ⟨O1512_latticeN hA, ?_⟩
  unfold Psi
  rw [if_neg hB, if_pos hA]

/-- A norm-5 point in the 6048-list: Psi = 1. -/
example : latticeN (repsV.getD 7 oneV).toVec = 5 ∧ Psi (repsV.getD 7 oneV).toVec = 1 := by
  have hB : (repsV.getD 7 oneV).toVec ∈ O6048 := (mem_O6048_iff _).2 ⟨repB_im, repB_nsplit⟩
  refine ⟨O6048_latticeN hB, ?_⟩
  unfold Psi
  rw [if_pos hB]

/-- A norm-5 point with nonzero real coordinate: Psi = 0, so (3) covers all of S5, not only Im5. -/
example : latticeN (repsV.getD 0 oneV).toVec = 5 ∧ Psi (repsV.getD 0 oneV).toVec = 0 := by
  have h : ¬ IsIm5 (repsV.getD 0 oneV).toVec := by
    rw [isIm5_iff]
    rintro ⟨-, h0⟩
    exact absurd h0 (by decide)
  have hA : (repsV.getD 0 oneV).toVec ∉ O1512 := fun h' => h ((isIm5_iff_mem _).2 (Or.inl h'))
  have hB : (repsV.getD 0 oneV).toVec ∉ O6048 := fun h' => h ((isIm5_iff_mem _).2 (Or.inr h'))
  refine ⟨by rw [← nV_eq]; decide, ?_⟩
  unfold Psi
  rw [if_neg hB, if_neg hA]

/-- The explicit maps preserve the ORIGINAL product. -/
example (l : ℕ) (c d : VecZ) :
    genZ l (latticeProduct c d) = latticeProduct (genZ l c) (genZ l d) ∧
      latticeN (genZ l c) = latticeN c :=
  ⟨(genZ_aut l).map_mul c d, (genZ_aut l).map_norm c⟩

/-- The four primary letters are not the identity. -/
example : gV0 (repsV.getD 7 oneV) ≠ repsV.getD 7 oneV ∧ gV1 (repsV.getD 7 oneV) ≠ repsV.getD 7 oneV ∧
    gV2 (repsV.getD 7 oneV) ≠ repsV.getD 7 oneV ∧ gV3 (repsV.getD 7 oneV) ≠ repsV.getD 7 oneV := by
  decide
