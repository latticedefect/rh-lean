import OriginalRootPower

open Complex Finset

namespace DesertRoot

/-- The additive complement of a root residue, using its least nonnegative representative. -/
def complement {ι : Type*} {d : ℕ} (hd : 0 < d) (r : ι → Fin d) : ι → Fin d :=
  fun p => ⟨(d - (r p : ℕ)) % d, Nat.mod_lt _ hd⟩

theorem complement_val {ι : Type*} {d : ℕ} (hd : 0 < d)
    (r : ι → Fin d) (p : ι) :
    (complement hd r p : ℕ) = if (r p : ℕ) = 0 then 0 else d - (r p : ℕ) := by
  unfold complement
  dsimp
  split_ifs with h
  · simp [h]
  · apply Nat.mod_eq_of_lt
    have := (r p).isLt
    omega

theorem add_complement_val {ι : Type*} {d : ℕ} (hd : 0 < d)
    (r : ι → Fin d) (p : ι) :
    (r p : ℕ) + (complement hd r p : ℕ) = if (r p : ℕ) = 0 then 0 else d := by
  rw [complement_val]
  split_ifs with h
  · simp [h]
  · have := (r p).isLt
    omega

theorem dvd_add_iff_complement {d : ℕ} (hd : 0 < d) (a b : Fin d) :
    d ∣ (a : ℕ) + (b : ℕ) ↔ (b : ℕ) = (d - (a : ℕ)) % d := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h0 : (a : ℕ) = 0
  · simp only [h0, zero_add, Nat.sub_zero, Nat.mod_self]
    exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hb, fun h => h ▸ dvd_zero d⟩
  · rw [Nat.mod_eq_of_lt (show d - (a : ℕ) < d by omega)]
    constructor
    · intro h
      have hz : (a : ℕ) + (b : ℕ) ≠ 0 := by omega
      have hl := Nat.le_of_dvd (by omega : 0 < (a : ℕ) + (b : ℕ)) h
      obtain ⟨k, hk⟩ := h
      have hk1 : k = 1 := by
        have : k < 2 := by
          apply (Nat.mul_lt_mul_left hd).mp
          omega
        have : k ≠ 0 := by intro he; simp [he] at hk; omega
        omega
      subst k
      omega
    · intro h
      rw [h, Nat.add_sub_of_le ha.le]

theorem complement_involutive {ι : Type*} {d : ℕ} (hd : 0 < d)
    (r : ι → Fin d) : complement hd (complement hd r) = r := by
  funext p
  apply Fin.ext
  symm
  apply (dvd_add_iff_complement hd _ _).mp
  rw [Nat.add_comm, add_complement_val]
  split_ifs <;> simp

/-- A root-level character on desert residue vectors. -/
noncomputable def residueCharacter {ι : Type*} [Fintype ι] {d : ℕ}
    (r ε : ι → Fin d) : ℂ :=
  ∏ p, Generations.rootOf d ^ ((ε p : ℕ) * (r p : ℕ))

theorem residue_character_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) (r s : ι → Fin d) :
    ∑ ε : ι → Fin d, residueCharacter r ε * residueCharacter s ε =
      if s = complement hd r then (d : ℂ) ^ Fintype.card ι else 0 := by
  classical
  have hprod : ∀ ε : ι → Fin d,
      residueCharacter r ε * residueCharacter s ε =
        ∏ p, Generations.rootOf d ^ ((ε p : ℕ) * ((r p : ℕ) + (s p : ℕ))) := by
    intro ε
    simp only [residueCharacter, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_add, Nat.mul_add]
  simp only [hprod]
  rw [Generations.root_monomial_sum hd]
  have he : (∀ p, d ∣ (r p : ℕ) + (s p : ℕ)) ↔ s = complement hd r := by
    constructor
    · intro h
      funext p
      apply Fin.ext
      exact (dvd_add_iff_complement hd _ _).mp (h p)
    · rintro rfl p
      rw [add_complement_val]
      split_ifs <;> simp
  simp only [he]

/-- Bilinear, rather than Hermitian, averaging pairs complementary residues.
No inequality or analytic cancellation is asserted. -/
theorem residue_family_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (hd : 0 < d) (B C : (ι → Fin d) → ℂ) :
    ∑ ε : ι → Fin d,
        (∑ r : ι → Fin d, residueCharacter r ε * B r) *
        (∑ s : ι → Fin d, residueCharacter s ε * C s) =
      (d : ℂ) ^ Fintype.card ι *
        ∑ r : ι → Fin d, B r * C (complement hd r) := by
  classical
  calc
    _ = ∑ r : ι → Fin d, ∑ s : ι → Fin d, ∑ ε : ι → Fin d,
        (residueCharacter r ε * residueCharacter s ε) * (B r * C s) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro ε _
      ring
    _ = ∑ r : ι → Fin d, ∑ s : ι → Fin d,
        (if s = complement hd r then (d : ℂ) ^ Fintype.card ι else 0) *
          (B r * C s) := by
      simp_rw [← Finset.sum_mul, residue_character_bilinear hd]
    _ = _ := by simp [ite_mul, Finset.mul_sum]

end DesertRoot
