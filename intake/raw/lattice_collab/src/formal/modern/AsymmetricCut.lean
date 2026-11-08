import UpperPrimeBand

open Finset Complex
namespace DesertRoot

open scoped Classical in
/-- Actual rectangular factor cuts, with the same partial-desert exponent
conditions as the equal-cut object. -/
noncomputable def rectangularCutPairs (D : Finset ℕ) (d A B k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 A).product (Finset.Icc 1 B)).filter fun ab =>
    ab.1 * ab.2 = k ^ d ∧
      (∀ p, p ∉ D → d ∣ ab.1.factorization p) ∧
      (∀ p, p ∉ D → d ∣ ab.2.factorization p)

noncomputable def rectangularCutCoefficient (D : Finset ℕ) (d A B k : ℕ) : ℂ :=
  ∑ ab ∈ rectangularCutPairs D d A B k, rootColor D d ab.1

/-- The two cut orientations are averaged before taking the real readout. -/
noncomputable def symmetricRectangularCoefficient (D : Finset ℕ) (d A B k : ℕ) : ℝ :=
  ((rectangularCutCoefficient D d A B k + rectangularCutCoefficient D d B A k) / 2).re

theorem rectangularCutPairs_swap {D : Finset ℕ} {d A B k : ℕ} {ab : ℕ × ℕ}
    (h : ab ∈ rectangularCutPairs D d A B k) :
    ab.swap ∈ rectangularCutPairs D d B A k := by
  classical
  rcases ab with ⟨a,b⟩
  change (b,a) ∈ rectangularCutPairs D d B A k
  have h' := Finset.mem_filter.mp h
  have hab := Finset.mem_product.mp h'.1
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨hab.2,hab.1⟩, ?_, h'.2.2.2,h'.2.2.1⟩
  simpa only [mul_comm] using h'.2.1

theorem rectangularCutCoefficient_conj (D : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (A B k : ℕ) :
    (starRingEnd ℂ) (rectangularCutCoefficient D d A B k) =
      rectangularCutCoefficient D d B A k := by
  classical
  unfold rectangularCutCoefficient
  rw [map_sum]
  apply Finset.sum_bij (fun ab _ => ab.swap)
  · intro ab hab
    exact rectangularCutPairs_swap hab
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro ab hab
    exact ⟨ab.swap, rectangularCutPairs_swap hab, Prod.swap_swap ab⟩
  · intro ab hab
    rcases ab with ⟨a,b⟩
    have h := Finset.mem_filter.mp hab
    have hc := Finset.mem_product.mp h.1
    have ha := (Finset.mem_Icc.mp hc.1).1
    have hb := (Finset.mem_Icc.mp hc.2).1
    exact (rootColor_complement hd (by omega : a ≠ 0)
      (by omega : b ≠ 0) h.2.1).symm

theorem symmetricRectangularCoefficient_eq_re (D : Finset ℕ) {d : ℕ}
    (hd : 0 < d) (A B k : ℕ) :
    symmetricRectangularCoefficient D d A B k = (rectangularCutCoefficient D d A B k).re := by
  unfold symmetricRectangularCoefficient
  rw [← rectangularCutCoefficient_conj D hd A B k, Complex.add_conj]
  simp

theorem rectangular_pair_of_left_support {D : Finset ℕ} {d A B k a b : ℕ}
    (ha : a ∈ Finset.Icc 1 A) (hb : b ∈ Finset.Icc 1 B)
    (hab : a * b = k ^ d) (hout : ∀ p, p ∉ D → a.factorization p = 0) :
    (a,b) ∈ rectangularCutPairs D d A B k := by
  classical
  have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
  have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb).1; omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab,?_,?_⟩
  · intro p hp
    rw [hout p hp]
    exact dvd_zero d
  · intro p hp
    have h : d ∣ (a*b).factorization p := by
      rw [hab]
      exact Generations.dvd_factorization_pow k d p
    simpa only [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hout p hp, zero_add] using h

/-- With raw short cutoff2 the actual pair set has one or two elements,
even for integers with primes outside D. Only2 must be retained in D. -/
theorem rectangularCutPairs_two {D : Finset ℕ} {d B k : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hD : 2 ∈ D) (hB : k ^ d ≤ B) :
    rectangularCutPairs D d 2 B k =
      insert (1,k^d) (if 2 ∣ k then {(2,k^d/2)} else ∅) := by
  classical
  have hkp : 0 < k ^ d := pow_pos hk _
  ext ab
  constructor
  · intro hab
    rcases ab with ⟨a,b⟩
    have h := Finset.mem_filter.mp hab
    have hc := Finset.mem_product.mp h.1
    have ha := Finset.mem_Icc.mp hc.1
    rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
    · have hb : b = k ^ d := by simpa using h.2.1
      simp [hb]
    · have hdivpow : 2 ∣ k ^ d := ⟨b,h.2.1.symm⟩
      have hdiv := Nat.prime_two.dvd_of_dvd_pow hdivpow
      have hb : b = k ^ d / 2 := by rw [← h.2.1]; omega
      simp [hdiv,hb]
  · intro hab
    rcases Finset.mem_insert.mp hab with hab | hab
    · subst ab
      apply rectangular_pair_of_left_support (by simp)
        (Finset.mem_Icc.mpr ⟨by omega,hB⟩) (by simp)
      intro p _
      simp
    · by_cases hdiv : 2 ∣ k
      · simp only [hdiv, if_true, Finset.mem_singleton] at hab
        subst ab
        have hdivpow : 2 ∣ k ^ d := dvd_pow hdiv hd.ne'
        have hmul : 2 * (k ^ d / 2) = k ^ d := Nat.mul_div_cancel' hdivpow
        have hquot : 0 < k ^ d / 2 := by omega
        apply rectangular_pair_of_left_support (by simp)
          (Finset.mem_Icc.mpr ⟨by omega,(Nat.div_le_self _ _).trans hB⟩) hmul
        intro p hp
        have hne : 2 ≠ p := by intro he; exact hp (he ▸ hD)
        have hfac : (2 : ℕ).factorization = Finsupp.single 2 1 := by
          simpa using (Nat.prime_two.factorization_pow (k := 1))
        simp [hfac,hne]
      · simp [hdiv] at hab

theorem rectangularCutCoefficient_two {D : Finset ℕ} {d B k : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hD : 2 ∈ D) (hB : k ^ d ≤ B) :
    rectangularCutCoefficient D d 2 B k =
      1 + if 2 ∣ k then Generations.rootOf d else 0 := by
  classical
  unfold rectangularCutCoefficient
  rw [rectangularCutPairs_two hd hk hD hB]
  have h1 : rootColor D d 1 = 1 := by simp [rootColor]
  have h2 : rootColor D d 2 = Generations.rootOf d := by
    simpa only [pow_one] using (rootColor_prime_power (d := d) (m := 1) Nat.prime_two hD)
  by_cases hdiv : 2 ∣ k <;> simp [hdiv,h1,h2]

/-- Exact real coefficient for the symmetrized raw-short-cut2 model. -/
theorem symmetricRectangularCoefficient_two {D : Finset ℕ} {d B k : ℕ}
    (hd : 0 < d) (hk : 0 < k) (hD : 2 ∈ D) (hB : k ^ d ≤ B) :
    symmetricRectangularCoefficient D d 2 B k =
      1 + if 2 ∣ k then (Generations.rootOf d).re else 0 := by
  rw [symmetricRectangularCoefficient_eq_re D hd, rectangularCutCoefficient_two hd hk hD hB]
  split_ifs <;> simp

theorem rootOf_re_abs_le_one (d : ℕ) : |(Generations.rootOf d).re| ≤ 1 := by
  simpa only [rootOf_norm] using Complex.abs_re_le_norm (Generations.rootOf d)

/-- Every actual rectangular pair restores the original complex exponent.
No full unequal-family expansion or analytic logarithmic quotient is assumed. -/
theorem rectangularCutCoefficient_clock (D : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (A B k : ℕ) (s : ℂ) :
    (∑ ab ∈ rectangularCutPairs D d A B k, rootColor D d ab.1 *
      (((ab.1 : ℝ) : ℂ) ^ (-(s / d)) * ((ab.2 : ℝ) : ℂ) ^ (-(s / d)))) =
      rectangularCutCoefficient D d A B k * ((k : ℝ) : ℂ) ^ (-s) := by
  classical
  unfold rectangularCutCoefficient
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ab hab
  rw [rootCutPair_cpow hd (Finset.mem_filter.mp hab).2.1]

end DesertRoot
