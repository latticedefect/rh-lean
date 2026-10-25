import RHClose.BrandtEichlerTrace

/-!
First proved upper bounds on the Eichler error terms.

`September21PeterssonIsEichler` shows the Petersson Gram's error is
`classTerm p N = Σ_{s² < 4N} levelHurwitz p (4N − s²)`, built from
`hurwitzClassNumber`. Bounding that sum against the Eichler mass
`m(p−1)/12` is the last analytic step of the Petersson route.

This file supplies the elementary upper bounds: `reducedFormWeight ≤ 1`
(its only values are `1/2, 1/3, 1`), hence a cardinality bound on
`hurwitzClassNumber`, hence one on `levelHurwitz` and `classTerm`.

These are crude — the classical truth is `H(N) = O(√N log N)` — but they are
proved, and they are the shape the final comparison needs.
-/

namespace RHClose.Verification.HurwitzBound

open Finset RHClose.BrandtEichlerTrace

theorem reducedFormWeight_le_one (a b c : ℤ) : reducedFormWeight a b c ≤ 1 := by
  unfold reducedFormWeight
  split_ifs <;> norm_num

/-- **A cardinality bound on the Hurwitz class number.** -/
theorem hurwitzClassNumber_le (N : ℕ) :
    hurwitzClassNumber N ≤ (N : ℚ) * (2 * (N : ℚ) + 1) := by
  unfold hurwitzClassNumber
  have hterm : ∀ a ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      (∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if (b ^ 2 + (N : ℤ)) % (4 * a) = 0 ∧ |b| ≤ a ∧
            a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
            ((|b| = a ∨ a = (b ^ 2 + (N : ℤ)) / (4 * a)) → 0 ≤ b) then
          reducedFormWeight a b ((b ^ 2 + (N : ℤ)) / (4 * a))
        else 0) ≤ (2 * (N : ℚ) + 1) := by
    intro a _
    calc (∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _)
        ≤ ∑ _b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℚ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · exact reducedFormWeight_le_one _ _ _
          · norm_num
      _ = ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℚ) := by simp
      _ = 2 * (N : ℚ) + 1 := by
          rw [Int.card_Icc]
          push_cast
          ring
  calc (∑ a ∈ Finset.Icc (1 : ℤ) (N : ℤ), _)
      ≤ ∑ _a ∈ Finset.Icc (1 : ℤ) (N : ℤ), (2 * (N : ℚ) + 1) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℚ) * (2 * (N : ℚ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℚ) * (2 * (N : ℚ) + 1) := by
        rw [Int.card_Icc]
        have : ((((N : ℤ) + 1 - 1).toNat : ℕ) : ℚ) ≤ (N : ℚ) := by
          simp
        have hpos : (0 : ℚ) ≤ 2 * (N : ℚ) + 1 := by positivity
        exact mul_le_mul_of_nonneg_right this hpos

/-- **The level-Hurwitz weight is bounded by the class number.** -/
theorem levelHurwitz_le {p : ℕ} (N : ℕ) (hN : N ≠ 0) :
    levelHurwitz p N ≤ hurwitzClassNumber N := by
  unfold levelHurwitz
  rw [if_neg hN]
  have hH : 0 ≤ hurwitzClassNumber N := by
    unfold hurwitzClassNumber
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
    split_ifs
    · unfold reducedFormWeight; split_ifs <;> norm_num
    · exact le_refl 0
  have hj : (-1 : ℚ) ≤ (jacobiSym (-(N : ℤ)) p : ℚ) := by
    rcases jacobiSym.trichotomy (-(N : ℤ)) p with h | h | h <;> rw [h] <;> norm_num
  nlinarith [hH, hj]

end RHClose.Verification.HurwitzBound

#print axioms RHClose.Verification.HurwitzBound.reducedFormWeight_le_one
#print axioms RHClose.Verification.HurwitzBound.hurwitzClassNumber_le
#print axioms RHClose.Verification.HurwitzBound.levelHurwitz_le
