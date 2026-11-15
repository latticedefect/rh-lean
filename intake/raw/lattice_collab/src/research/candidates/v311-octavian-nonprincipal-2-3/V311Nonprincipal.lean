import V311NormSix

/-!
V311 non-principality of the right-right intersection `R c2 ⊓ R c3` of the literal native
elements of norms `(2, 3)`, for every native generator (zero included), its additive index and
finiteness, and the explicit physical form. `R`, `physicalRight` and their bridges are the V310
constants of `DesertOctavian.V305Nonprincipal`. Structural facts only.
-/
noncomputable section
namespace DesertOctavian.V311Nonprincipal23
open DesertOctavian
open DesertOctavian.V305Nonprincipal hiding c2 c3 right_right_nonprincipal right_right_index
  right_right_finite physical_right_right_nonprincipal right_right_joint_surjective

theorem norm_eq_six (n p q W W' : ℤ) (hn : 0 ≤ n) (hp : n = 2 * p) (hq : n = 3 * q)
    (hW : n * W = 18) (hW' : n * W' = 12) : n = 6 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = 3 * r := ⟨p - q, by omega⟩
  subst hp
  have h3 : r * W = 3 := by linarith
  have h2 : r * W' = 2 := by linarith
  have h1 : r * (W - W') = 1 := by linear_combination h3 - h2
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · subst h
    norm_num
  · subst h
    norm_num at hn

theorem three_smul_c2_mem : (3 : ℤ) • c2 ∈ R c2 ⊓ R c3 := by
  refine Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ (self_mem_R c2), ?_⟩
  have h := norm_smul_mem_R c3 c2
  rwa [latticeN_c3] at h

theorem two_smul_c3_mem : (2 : ℤ) • c3 ∈ R c2 ⊓ R c3 := by
  refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (self_mem_R c3)⟩
  have h := norm_smul_mem_R c2 c3
  rwa [latticeN_c2] at h

/-- A generator of the intersection would have norm `6` and satisfy `KR`. -/
theorem generator_necessary (x : VecZ) (h : R c2 ⊓ R c3 = R x) : latticeN x = 6 ∧ KR x := by
  have hle : R x ≤ R c2 ⊓ R c3 := h.ge
  refine ⟨?_, (KR_iff_le x).2 hle⟩
  have hx := hle (self_mem_R x)
  obtain ⟨u, hu⟩ := mem_R.1 (Submodule.mem_inf.1 hx).1
  obtain ⟨u', hu'⟩ := mem_R.1 (Submodule.mem_inf.1 hx).2
  have m1 : (3 : ℤ) • c2 ∈ R x := by
    rw [← h]
    exact three_smul_c2_mem
  have m2 : (2 : ℤ) • c3 ∈ R x := by
    rw [← h]
    exact two_smul_c3_mem
  obtain ⟨w, hw⟩ := mem_R.1 m1
  obtain ⟨w', hw'⟩ := mem_R.1 m2
  have e1 := latticeN_mul u c2
  rw [hu, latticeN_c2] at e1
  have e2 := latticeN_mul u' c3
  rw [hu', latticeN_c3] at e2
  have e3 := latticeN_mul w x
  rw [hw, latticeN_zsmul, latticeN_c2] at e3
  have e4 := latticeN_mul w' x
  rw [hw', latticeN_zsmul, latticeN_c3] at e4
  exact norm_eq_six (latticeN x) (latticeN u) (latticeN u') (latticeN w) (latticeN w')
    (latticeN_nonneg x) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The intersection of the two right images is not a right image of any native element. -/
theorem right_right_nonprincipal (x : VecZ) : R c2 ⊓ R c3 ≠ R x := by
  intro h
  obtain ⟨h6, hK⟩ := generator_necessary x h
  exact no_norm_six_KR x h6 hK

theorem literal_joint_surjective :
    Function.Surjective (fun v : VecZ => ((R c2).mkQ v, (R c3).mkQ v)) :=
  joint_surjective_of_coprime _ _ 2 3 coprime_2_3 (natCast_smul_mem_R c2 2 nat_c2)
    (natCast_smul_mem_R c3 3 nat_c3)

theorem right_right_index : Nat.card (VecZ ⧸ (R c2 ⊓ R c3)) = 6 ^ 4 :=
  (inf_card_of_coprime _ _ 2 3 coprime_2_3 (natCast_smul_mem_R c2 2 nat_c2)
    (natCast_smul_mem_R c3 3 nat_c3) (card_R c2 2 (by norm_num) nat_c2)
    (card_R c3 3 (by norm_num) nat_c3)).trans (by norm_num)

theorem right_right_finite : Finite (VecZ ⧸ (R c2 ⊓ R c3)) :=
  Nat.finite_of_card_ne_zero (by rw [right_right_index]; norm_num)

/-! ### Explicit physical right-right form -/

theorem physicalRight_c2_eq_image : physicalRight c2 = phys '' (R c2 : Set VecZ) :=
  physicalRight_eq_image c2

theorem physicalRight_c3_eq_image : physicalRight c3 = phys '' (R c3 : Set VecZ) :=
  physicalRight_eq_image c3

theorem physicalRight_inter_c2_c3 :
    physicalRight c2 ∩ physicalRight c3 =
      phys '' ((R c2 ⊓ R c3 : Submodule ℤ VecZ) : Set VecZ) :=
  physicalRight_inter_eq_image c2 c3

theorem physical_right_right_nonprincipal (x : VecZ) :
    physicalRight c2 ∩ physicalRight c3 ≠ physicalRight x := by
  intro h
  apply right_right_nonprincipal x
  ext z
  have key := Set.ext_iff.1 h (phys z)
  rw [Set.mem_inter_iff, phys_mem_physicalRight, phys_mem_physicalRight,
    phys_mem_physicalRight] at key
  rw [Submodule.mem_inf]
  exact key

end DesertOctavian.V311Nonprincipal23
