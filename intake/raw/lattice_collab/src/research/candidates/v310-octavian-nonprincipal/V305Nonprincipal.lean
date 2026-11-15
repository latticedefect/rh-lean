import V305Containment

/-!
V310 non-principality of the intersections of one-sided multiplication images of norms
`(3, 401)` in the native lattice, in all four orientation rows, for every native generator
(zero included), and the explicit physical right-right form. Structural facts only.
-/
noncomputable section
namespace DesertOctavian.V305Nonprincipal
open DesertOctavian

theorem norm_eq_1203 (n p q W W' : ℤ) (hn : 0 ≤ n) (hp : n = 401 * p) (hq : n = 3 * q)
    (hW : n * W = 482403) (hW' : n * W' = 3609) : n = 1203 := by
  obtain ⟨r, rfl⟩ : ∃ r, p = 3 * r := ⟨2 * q - 267 * p, by omega⟩
  subst hp
  have h3 : r * W' = 3 := by linarith
  have h401 : r * W = 401 := by linarith
  have h1 : r * (134 * W' - W) = 1 := by linear_combination 134 * h3 - h401
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · subst h
    norm_num
  · subst h
    norm_num at hn

/-- Common core of the two left-output rows. -/
theorem left_output_core (I : Submodule ℤ VecZ) (x : VecZ) (hc : I ≤ L c)
    (h3 : ∀ z ∈ I, ∃ q : ℤ, latticeN z = 3 * q)
    (hb : (401 : ℤ) • b ∈ I) (h3c : (3 : ℤ) • c ∈ I) : I ≠ L x := by
  intro h
  subst h
  have hx : x ∈ L x := self_mem_L x
  obtain ⟨u, hu⟩ := mem_L.1 (hc hx)
  obtain ⟨q, hq⟩ := h3 x hx
  obtain ⟨w, hw⟩ := mem_L.1 hb
  obtain ⟨w', hw'⟩ := mem_L.1 h3c
  have e1 := latticeN_mul c u
  rw [hu, latticeN_c] at e1
  have e2 := latticeN_mul x w
  rw [hw, latticeN_zsmul, latticeN_b] at e2
  have e3 := latticeN_mul x w'
  rw [hw', latticeN_zsmul, latticeN_c] at e3
  have hN : latticeN x = 1203 :=
    norm_eq_1203 (latticeN x) (latticeN u) q (latticeN w) (latticeN w') (latticeN_nonneg x) e1 hq
      (by linarith) (by linarith)
  exact no_left_containment x hN hc

theorem smul_b_mem_L_c : (401 : ℤ) • b ∈ L c := by
  have h := norm_smul_mem_L c b
  rwa [latticeN_c] at h

theorem smul_c_mem_L_b : (3 : ℤ) • c ∈ L b := by
  have h := norm_smul_mem_L b c
  rwa [latticeN_b] at h

theorem smul_c_mem_R_b : (3 : ℤ) • c ∈ R b := by
  have h := norm_smul_mem_R b c
  rwa [latticeN_b] at h

theorem left_left_nonprincipal (x : VecZ) : L b ⊓ L c ≠ L x := by
  refine left_output_core _ x inf_le_right ?_ ?_ ?_
  · intro z hz
    obtain ⟨y, rfl⟩ := mem_L.1 (Submodule.mem_inf.1 hz).1
    exact ⟨latticeN y, by rw [latticeN_mul, latticeN_b]⟩
  · exact Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ (self_mem_L b), smul_b_mem_L_c⟩
  · exact Submodule.mem_inf.2 ⟨smul_c_mem_L_b, Submodule.smul_mem _ _ (self_mem_L c)⟩

theorem right_left_nonprincipal (x : VecZ) : R b ⊓ L c ≠ L x := by
  refine left_output_core _ x inf_le_right ?_ ?_ ?_
  · intro z hz
    obtain ⟨y, rfl⟩ := mem_R.1 (Submodule.mem_inf.1 hz).1
    exact ⟨latticeN y, by rw [latticeN_mul, latticeN_b, mul_comm]⟩
  · exact Submodule.mem_inf.2 ⟨Submodule.smul_mem _ _ (self_mem_R b), smul_b_mem_L_c⟩
  · exact Submodule.mem_inf.2 ⟨smul_c_mem_R_b, Submodule.smul_mem _ _ (self_mem_L c)⟩

theorem right_right_nonprincipal (x : VecZ) : R c2 ⊓ R c3 ≠ R x := by
  intro h
  apply left_left_nonprincipal (conjCoefficients x)
  ext z
  rw [Submodule.mem_inf, ← conj_mem_R_iff z b, ← conj_mem_R_iff z c, conj_b, conj_c,
    ← Submodule.mem_inf, h, ← conj_mem_R_iff z (conjCoefficients x), conj_conj]

theorem left_right_nonprincipal (x : VecZ) : L c2 ⊓ R c3 ≠ R x := by
  intro h
  apply right_left_nonprincipal (conjCoefficients x)
  ext z
  rw [Submodule.mem_inf, ← conj_mem_L_iff z b, ← conj_mem_R_iff z c, conj_b, conj_c,
    ← Submodule.mem_inf, h, ← conj_mem_R_iff z (conjCoefficients x), conj_conj]

/-! ### Explicit physical right-right form -/

/-- `O * (phys a)` with `O = {phys v | v : VecZ}`, in the existing physical coordinates. -/
def physicalRight (a : VecZ) : Set VecR := {z : VecR | ∃ v : VecZ, star (phys v) (phys a) = z}

theorem mem_physicalRight {a : VecZ} {z : VecR} :
    z ∈ physicalRight a ↔ ∃ v : VecZ, star (phys v) (phys a) = z := Iff.rfl

theorem phys_mem_physicalRight (a z : VecZ) : phys z ∈ physicalRight a ↔ z ∈ R a := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := mem_physicalRight.1 h
    rw [phys_mul] at hv
    exact mem_R.2 ⟨v, phys_injective hv⟩
  · intro h
    obtain ⟨v, hv⟩ := mem_R.1 h
    exact mem_physicalRight.2 ⟨v, by rw [phys_mul, hv]⟩

/-- Native-to-physical image equality. -/
theorem physicalRight_eq_image (a : VecZ) : physicalRight a = phys '' (R a : Set VecZ) := by
  ext z
  constructor
  · intro h
    obtain ⟨v, hv⟩ := mem_physicalRight.1 h
    exact (Set.mem_image _ _ _).2
      ⟨latticeProduct v a, mem_R.2 ⟨v, rfl⟩, by rw [← phys_mul]; exact hv⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (Set.mem_image _ _ _).1 h
    exact (phys_mem_physicalRight a y).2 hy

/-- Native-to-physical intersection equality. -/
theorem physicalRight_inter_eq_image (a d : VecZ) :
    physicalRight a ∩ physicalRight d = phys '' ((R a ⊓ R d : Submodule ℤ VecZ) : Set VecZ) := by
  ext z
  constructor
  · intro h
    obtain ⟨ha, hd⟩ := (Set.mem_inter_iff _ _ _).1 h
    obtain ⟨v, hv⟩ := mem_physicalRight.1 ha
    rw [phys_mul] at hv
    subst hv
    exact (Set.mem_image _ _ _).2 ⟨latticeProduct v a,
      Submodule.mem_inf.2 ⟨mem_R.2 ⟨v, rfl⟩, (phys_mem_physicalRight d _).1 hd⟩, rfl⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (Set.mem_image _ _ _).1 h
    have hy' := Submodule.mem_inf.1 hy
    exact (Set.mem_inter_iff _ _ _).2
      ⟨(phys_mem_physicalRight a y).2 hy'.1, (phys_mem_physicalRight d y).2 hy'.2⟩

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

end DesertOctavian.V305Nonprincipal
