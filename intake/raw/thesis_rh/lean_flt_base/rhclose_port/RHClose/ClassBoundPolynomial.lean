import RHClose.BrandtSerreTrace

/-!
# ClassBoundPolynomial — elementary growth bounds for the saved Hurwitz census

The moving Brandt/Pólya edge error needs a level-independent majorant that
grows at most polynomially in the tooth indices. These bounds use only the
finite reduced-form definition already in `BrandtEichlerTrace`; they do not
assume the still-open Kronecker--Hurwitz identity.
-/

namespace RHClose.ClassBoundPolynomial

open RHClose.BrandtEichlerTrace RHClose.BrandtSerreTrace
open scoped BigOperators

noncomputable section

theorem reducedFormWeight_le_one (a b c : ℤ) :
    reducedFormWeight a b c ≤ 1 := by
  unfold reducedFormWeight
  split_ifs <;> norm_num

/-- A deliberately coarse quadratic bound from the finite enumeration box. -/
theorem hurwitzClassNumber_le_box (N : ℕ) :
    hurwitzClassNumber N ≤ (N : ℚ) * (2 * N + 1) := by
  unfold hurwitzClassNumber
  calc
    (∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ b ∈ Finset.Icc (-(N : ℤ)) N,
      if (b ^ 2 + (N : ℤ)) % (4 * a) = 0 ∧ |b| ≤ a ∧
          a ≤ (b ^ 2 + (N : ℤ)) / (4 * a) ∧
          ((|b| = a ∨ a = (b ^ 2 + (N : ℤ)) / (4 * a)) → 0 ≤ b) then
        reducedFormWeight a b ((b ^ 2 + (N : ℤ)) / (4 * a)) else 0) ≤
      ∑ a ∈ Finset.Icc (1 : ℤ) N, ∑ _b ∈ Finset.Icc (-(N : ℤ)) N,
        (1 : ℚ) := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          split_ifs
          · exact reducedFormWeight_le_one _ _ _
          · norm_num
    _ = (N : ℚ) * (2 * N + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hAz : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℤ) = N := by
        have hle : (1 : ℤ) ≤ (N : ℤ) + 1 := by omega
        have h := Int.card_Icc_of_le (1 : ℤ) (N : ℤ) hle
        omega
      have hBz : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℤ) = 2 * (N : ℤ) + 1 := by
        have hle : -(N : ℤ) ≤ (N : ℤ) + 1 := by omega
        have h := Int.card_Icc_of_le (-(N : ℤ)) (N : ℤ) hle
        omega
      have hA : ((Finset.Icc (1 : ℤ) (N : ℤ)).card : ℚ) = N := by exact_mod_cast hAz
      have hB : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℚ) = 2 * N + 1 := by
        exact_mod_cast hBz
      rw [hA, hB]

/-- A coarse cubic majorant for the level-independent class term.  The
strength of the bound is unimportant; polynomial growth is what the Pólya
edge-tail argument will need. -/
theorem classBound_le_cubic (N : ℕ) :
    classBound N ≤ (4 * (N : ℝ) + 1) ^ 2 * (8 * N + 1) := by
  have hterm : ∀ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      (if s ^ 2 < 4 * (N : ℤ) then
          ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) ≤
        (4 * (N : ℝ) + 1) * (8 * N + 1) := by
    intro s _
    split_ifs with hs
    · let M := 4 * N - s.natAbs ^ 2
      have hH : ((hurwitzClassNumber M : ℚ) : ℝ) ≤
          (M : ℝ) * (2 * M + 1) := by
        exact_mod_cast hurwitzClassNumber_le_box M
      have hMN : (M : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (Nat.sub_le (4 * N) (s.natAbs ^ 2))
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hprod : (M : ℝ) * (2 * M + 1) ≤
          (4 * (N : ℝ) + 1) * (8 * N + 1) := by
        have hA : (M : ℝ) ≤ 4 * (N : ℝ) + 1 := by linarith
        have hB : 2 * (M : ℝ) + 1 ≤ 8 * N + 1 := by linarith
        calc
          (M : ℝ) * (2 * M + 1) ≤
              (4 * (N : ℝ) + 1) * (2 * M + 1) :=
            mul_le_mul_of_nonneg_right hA (by positivity)
          _ ≤ (4 * (N : ℝ) + 1) * (8 * N + 1) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
      exact hH.trans hprod
    · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      positivity
  unfold classBound
  calc
    (∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
      if s ^ 2 < 4 * (N : ℤ) then
        ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0) ≤
      ∑ _s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
        ((4 * (N : ℝ) + 1) * (8 * N + 1)) := by
          apply Finset.sum_le_sum
          exact hterm
    _ = (4 * (N : ℝ) + 1) ^ 2 * (8 * N + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hcardZ : ((Finset.Icc (-(2 * (N : ℤ))) (2 * N)).card : ℤ) =
          4 * (N : ℤ) + 1 := by
        have hle : -(2 * (N : ℤ)) ≤ (2 * N : ℤ) + 1 := by omega
        have h := Int.card_Icc_of_le (-(2 * (N : ℤ))) (2 * N : ℤ) hle
        omega
      have hcard : ((Finset.Icc (-(2 * (N : ℤ))) (2 * N)).card : ℝ) =
          4 * (N : ℝ) + 1 := by exact_mod_cast hcardZ
      rw [hcard]
      ring

end

#print axioms RHClose.ClassBoundPolynomial.reducedFormWeight_le_one
#print axioms RHClose.ClassBoundPolynomial.hurwitzClassNumber_le_box
#print axioms RHClose.ClassBoundPolynomial.classBound_le_cubic
