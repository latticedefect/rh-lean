import ShiftedCharacters

open Complex Finset

namespace DesertRoot

/-- Outside-D divisibility of both factors supplies the missing product
conditions once the retained-prime character average has been performed. -/
theorem admissible_product_condition_iff {D : Finset ℕ} {d N a b : ℕ}
    (ha : a ∈ rootAdmissibleIntegers D d N)
    (hb : b ∈ rootAdmissibleIntegers D d N) :
    (∀ p : D, d ∣ (a * b).factorization p) ↔
      ∀ p, d ∣ (a * b).factorization p := by
  have ha' := mem_rootAdmissibleIntegers.mp ha
  have hb' := mem_rootAdmissibleIntegers.mp hb
  have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha'.1).1; omega
  have hb0 : b ≠ 0 := by have := (Finset.mem_Icc.mp hb'.1).1; omega
  constructor
  · intro h p
    by_cases hp : p ∈ D
    · exact h ⟨p, hp⟩
    · rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      exact dvd_add (ha'.2 p hp) (hb'.2 p hp)
  · intro h p
    exact h p

/-- Expand the literal shifted family and perform its finite character
average. The arbitrary weights and the two original integer cutoffs remain. -/
theorem shifted_admissible_weighted_pair_sum {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (f : ℕ → ℂ) :
    ∑ ε : D → Fin d,
        (∑ a ∈ rootAdmissibleIntegers D d N, Generations.lamN d ε a * f a) *
        (∑ b ∈ rootAdmissibleIntegers D d N,
          Generations.lamN d (shiftColors hd ε) b * f b) =
      (d : ℂ) ^ D.card *
        ∑ ab ∈ rootAdmissiblePairs D d N, rootColor D d ab.2 * (f ab.1 * f ab.2) := by
  classical
  calc
    _ = ∑ a ∈ rootAdmissibleIntegers D d N,
        ∑ b ∈ rootAdmissibleIntegers D d N,
          (∑ ε : D → Fin d,
            Generations.lamN d ε a * Generations.lamN d (shiftColors hd ε) b) *
              (f a * f b) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro ε _
      ring
    _ = ∑ a ∈ rootAdmissibleIntegers D d N,
        ∑ b ∈ rootAdmissibleIntegers D d N,
          (if ∀ p, d ∣ (a * b).factorization p
            then (d : ℂ) ^ D.card * rootColor D d b else 0) * (f a * f b) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have ha0 : a ≠ 0 := by
        have := (Finset.mem_Icc.mp (mem_rootAdmissibleIntegers.mp ha).1).1
        omega
      have hb0 : b ≠ 0 := by
        have := (Finset.mem_Icc.mp (mem_rootAdmissibleIntegers.mp hb).1).1
        omega
      rw [shifted_character_pair_sum hd ha0 hb0]
      simp only [admissible_product_condition_iff ha hb]
    _ = _ := by
      simp only [rootAdmissiblePairs, Finset.sum_filter, Finset.mul_sum]
      have hp : (∑ ab ∈ (rootAdmissibleIntegers D d N).product
          (rootAdmissibleIntegers D d N),
          (d : ℂ) ^ D.card *
            if ∀ p, d ∣ (ab.1 * ab.2).factorization p
            then rootColor D d ab.2 * (f ab.1 * f ab.2) else 0) =
          ∑ a ∈ rootAdmissibleIntegers D d N,
            ∑ b ∈ rootAdmissibleIntegers D d N,
              (d : ℂ) ^ D.card *
                if ∀ p, d ∣ (a * b).factorization p
                then rootColor D d b * (f a * f b) else 0 :=
        Finset.sum_product _ _ _
      rw [hp]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> ring

theorem rootAdmissiblePairs_swap {D : Finset ℕ} {d N : ℕ} {ab : ℕ × ℕ}
    (h : ab ∈ rootAdmissiblePairs D d N) : ab.swap ∈ rootAdmissiblePairs D d N := by
  rw [mem_rootAdmissiblePairs] at h ⊢
  exact ⟨h.2.1, h.1, by simpa only [Prod.swap, mul_comm] using h.2.2⟩

/-- Equal factor weights make either endpoint's positive color convention
equivalent in the actual ordered-pair sum. -/
theorem admissible_color_swap (D : Finset ℕ) (d N : ℕ) (f : ℕ → ℂ) :
    (∑ ab ∈ rootAdmissiblePairs D d N, rootColor D d ab.2 * (f ab.1 * f ab.2)) =
      ∑ ab ∈ rootAdmissiblePairs D d N, rootColor D d ab.1 * (f ab.1 * f ab.2) := by
  classical
  apply Finset.sum_bij (fun ab _ => ab.swap)
  · intro ab hab
    exact rootAdmissiblePairs_swap hab
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro ab hab
    exact ⟨ab.swap, rootAdmissiblePairs_swap hab, Prod.swap_swap ab⟩
  · intro ab _
    change rootColor D d ab.2 * (f ab.1 * f ab.2) =
      rootColor D d ab.2 * (f ab.2 * f ab.1)
    ring

/-- The full actual one-step shifted family correlation, with original
integer cutoffs and the same root-level exponent in both factors. -/
theorem partial_root_shifted_pair_sum {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (s : ℂ) :
    ∑ ε : D → Fin d,
        partialRootMember D d N (s / d) ε *
        partialRootMember D d N (s / d) (shiftColors hd ε) =
      (d : ℂ) ^ D.card *
        ∑ ab ∈ rootAdmissiblePairs D d N, rootColor D d ab.1 *
          (((ab.1 : ℝ) : ℂ) ^ (-(s / d)) * ((ab.2 : ℝ) : ℂ) ^ (-(s / d))) := by
  change (∑ ε : D → Fin d,
    (∑ a ∈ rootAdmissibleIntegers D d N,
      Generations.lamN d ε a * ((a : ℝ) : ℂ) ^ (-(s / d))) *
    (∑ b ∈ rootAdmissibleIntegers D d N,
      Generations.lamN d (shiftColors hd ε) b * ((b : ℝ) : ℂ) ^ (-(s / d)))) = _
  rw [shifted_admissible_weighted_pair_sum hd]
  congr 1
  exact admissible_color_swap D d N (fun n : ℕ => ((n : ℝ) : ℂ) ^ (-(s / d)))

end DesertRoot
