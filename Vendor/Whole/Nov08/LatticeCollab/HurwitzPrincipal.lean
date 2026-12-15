import Vendor.Whole.Nov08.LatticeCollab.HurwitzDivision

namespace DesertOctavian.V172

/-- A concrete right ideal of the actual rational Hurwitz order. -/
def IsHurwitzRightIdeal (I : Set Q) : Prop :=
  (∀ x ∈ I, IsHurwitz x) ∧ (0 ∈ I) ∧
    (∀ x ∈ I, ∀ y ∈ I, x - y ∈ I) ∧
    (∀ x ∈ I, ∀ q : Q, IsHurwitz q → x * q ∈ I)

theorem isHurwitz_normSq_nat {a : Q} (ha : IsHurwitz a) :
    ∃ n : ℕ, Quaternion.normSq a = (n : ℚ) := by
  obtain ⟨z, hz, hnorm⟩ := isHurwitz_normSq_integer ha
  refine ⟨z.toNat, ?_⟩
  rw [hnorm]
  exact_mod_cast (Int.toNat_of_nonneg hz).symm

/-- Every nonzero concrete right ideal has a smallest-norm generator. All
quotients are in the actual order, and multiplication is on the right. -/
theorem hurwitz_right_ideal_principal (I : Set Q) (hI : IsHurwitzRightIdeal I)
    (hne : ∃ x ∈ I, x ≠ 0) :
    ∃ b ∈ I, b ≠ 0 ∧
      (∀ x ∈ I, x ≠ 0 → Quaternion.normSq b ≤ Quaternion.normSq x) ∧
      (∀ x : Q, x ∈ I ↔ ∃ q : Q, IsHurwitz q ∧ x = b * q) := by
  classical
  let P : ℕ → Prop := fun n => ∃ x ∈ I, x ≠ 0 ∧ Quaternion.normSq x = (n : ℚ)
  have hex : ∃ n, P n := by
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨n, hn⟩ := isHurwitz_normSq_nat (hI.1 x hx)
    exact ⟨n, x, hx, hx0, hn⟩
  obtain ⟨b, hb, hb0, hbn⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ I, x ≠ 0 → Quaternion.normSq b ≤ Quaternion.normSq x := by
    intro x hx hx0
    obtain ⟨n, hn⟩ := isHurwitz_normSq_nat (hI.1 x hx)
    have hnmin : Nat.find hex ≤ n := Nat.find_min' hex ⟨x, hx, hx0, hn⟩
    rw [hbn, hn]
    exact_mod_cast hnmin
  refine ⟨b, hb, hb0, hmin, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨q, r, hq, _hr, hdecomp, hrle, hhalf⟩ :=
      hurwitz_right_division (hI.1 x hx) (hI.1 b hb) hb0
    have hrI : r ∈ I := by
      have hr : r = x - b * q := by rw [hdecomp]; noncomm_ring
      rw [hr]
      exact hI.2.2.1 x hx (b * q) (hI.2.2.2 b hb q hq)
    have hr0 : r = 0 := by
      by_contra hr0
      have := hmin r hrI hr0
      linarith
    exact ⟨q, hq, by simpa [hr0] using hdecomp⟩
  · rintro ⟨q, hq, rfl⟩
    exact hI.2.2.2 b hb q hq

/-- The integer-coordinate carrier has exactly the ordered four-square norm. -/
theorem integerQ_normSq (v : IVec) :
    Quaternion.normSq (integerQ v) = ((∑ i : Fin 4, v i ^ 2 : ℤ) : ℚ) := by
  -- PORT: the projection lemmas of `integerQ` (HurwitzOrder), not the definition; was `simp [Quaternion.normSq_def', integerQ, Fin.sum_univ_succ]`
  simp [Quaternion.normSq_def', Fin.sum_univ_succ]
  ring

/-- Integral coordinates can be chosen without changing the entire right
ideal, its smallest nonzero norm, or the side of multiplication. -/
theorem hurwitz_right_ideal_integer_generator (I : Set Q)
    (hI : IsHurwitzRightIdeal I) (hne : ∃ x ∈ I, x ≠ 0) :
    ∃ v : IVec, integerQ v ∈ I ∧ integerQ v ≠ 0 ∧
      (∀ x ∈ I, x ≠ 0 → Quaternion.normSq (integerQ v) ≤ Quaternion.normSq x) ∧
      (∀ x : Q, x ∈ I ↔ ∃ q : Q, IsHurwitz q ∧ x = integerQ v * q) := by
  obtain ⟨b, hb, hb0, hmin, hgen⟩ := hurwitz_right_ideal_principal I hI hne
  obtain ⟨u, v, hu, hsu, _hn, _hu1, _hu2, hv, hinv, hnorm⟩ :=
    right_integral_unit_associate (hI.1 b hb)
  have hvI : integerQ v ∈ I := by
    rw [← hv]
    exact hI.2.2.2 b hb u hu
  refine ⟨v, hvI, ?_, ?_, ?_⟩
  · intro hz
    apply hb0
    rw [hz, zero_mul] at hinv
    exact hinv.symm
  · intro x hx hx0
    rw [hnorm]
    exact hmin x hx hx0
  · intro x
    constructor
    · intro hx
      obtain ⟨q, hq, he⟩ := (hgen x).mp hx
      refine ⟨star u * q, isHurwitz_mul hsu hq, ?_⟩
      rw [← mul_assoc, hinv]
      exact he
    · rintro ⟨q, hq, rfl⟩
      exact hI.2.2.2 (integerQ v) hvI q hq

end DesertOctavian.V172
