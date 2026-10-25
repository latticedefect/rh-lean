import ClassicalRH.Confluence.CombBridge
import ClassicalRH.Confluence.ClassNumberComb

/-!
# `CombEval` — the Dirichlet cancellation brick at instances

Instance evaluations of the proved `CombBridge.vonMangoldt_mul_sigma_one`
(`Λ ∗ σ₁ = log ∗ id`), computed directly from Mathlib's own Dirichlet
convolution (`ArithmeticFunction.mul_apply` over `Nat.divisorsAntidiagonal`)
with the prime/prime-power values of `Λ`
(`ArithmeticFunction.vonMangoldt_apply_prime`,
`ArithmeticFunction.vonMangoldt_apply_pow`) and σ₁(n) supplied in
Hurwitz-class-number form by `ClassNumberComb.kh_one .. kh_five`
(receipt 203, `ClassNumberComb.sigma_one_one .. sigma_one_five`).
Together: `(Λ ∗ σ₁)(n)` at `n = 2, 3, 4, 5` lands on `log 2`, `log 3`,
`4 log 2`, `log 5` — the comb's weights recovered from the crystal's
row-sum function, with the row sums themselves resting on class numbers.
Ledger-fixed 2026-07-10 ("continued 13"); statements may not be altered.

Together they make Λ-from-class-numbers a kernel chain at `n ≤ 5`.
Background lane: no root-socket claim.
-/

namespace ClassicalRH.Confluence.CombEval

open ArithmeticFunction ClassicalRH.Confluence.ClassNumberComb

/-- `Λ(2) = log 2` (2 is prime). -/
private theorem vonMangoldt_two :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) 2 = Real.log 2 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by decide)

/-- `Λ(3) = log 3` (3 is prime). -/
private theorem vonMangoldt_three :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) 3 = Real.log 3 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by decide)

/-- `Λ(5) = log 5` (5 is prime). -/
private theorem vonMangoldt_five :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) 5 = Real.log 5 :=
  ArithmeticFunction.vonMangoldt_apply_prime (by decide)

/-- `Λ(4) = log 2` (4 = 2² is a prime power, collapsing to `Λ(2)`). -/
private theorem vonMangoldt_four :
    (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) 4 = Real.log 2 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact vonMangoldt_two

/-- `(Λ ∗ σ₁)(2) = Λ(1)σ₁(2) + Λ(2)σ₁(1) = log 2`. -/
theorem eval_two :
    ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.sigma 1)) 2 = Real.log 2 := by
  have hset : Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} := by decide
  rw [ArithmeticFunction.mul_apply, hset,
      Finset.sum_pair (by decide : ((1, 2) : ℕ × ℕ) ≠ (2, 1))]
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.vonMangoldt_apply_one,
        vonMangoldt_two, sigma_one_two]

/-- `(Λ ∗ σ₁)(3) = Λ(1)σ₁(3) + Λ(3)σ₁(1) = log 3`. -/
theorem eval_three :
    ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.sigma 1)) 3 = Real.log 3 := by
  have hset : Nat.divisorsAntidiagonal 3 = {(1, 3), (3, 1)} := by decide
  rw [ArithmeticFunction.mul_apply, hset,
      Finset.sum_pair (by decide : ((1, 3) : ℕ × ℕ) ≠ (3, 1))]
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.vonMangoldt_apply_one,
        vonMangoldt_three, sigma_one_three]

/-- `(Λ ∗ σ₁)(5) = Λ(1)σ₁(5) + Λ(5)σ₁(1) = log 5`. -/
theorem eval_five :
    ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.sigma 1)) 5 = Real.log 5 := by
  have hset : Nat.divisorsAntidiagonal 5 = {(1, 5), (5, 1)} := by decide
  rw [ArithmeticFunction.mul_apply, hset,
      Finset.sum_pair (by decide : ((1, 5) : ℕ × ℕ) ≠ (5, 1))]
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.vonMangoldt_apply_one,
        vonMangoldt_five, sigma_one_five]

/-- `(Λ ∗ σ₁)(4) = Λ(1)σ₁(4) + Λ(2)σ₁(2) + Λ(4)σ₁(1) = 0 + 3 log 2 + log 2
= 4 log 2`. -/
theorem eval_four :
    ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.sigma 1)) 4 = 4 * Real.log 2 := by
  have hset : Nat.divisorsAntidiagonal 4 = insert (1, 4) {(2, 2), (4, 1)} := by decide
  rw [ArithmeticFunction.mul_apply, hset,
      Finset.sum_insert (by decide : ((1, 4) : ℕ × ℕ) ∉ ({(2, 2), (4, 1)} : Finset (ℕ × ℕ))),
      Finset.sum_pair (by decide : ((2, 2) : ℕ × ℕ) ≠ (4, 1))]
  simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.vonMangoldt_apply_one,
        vonMangoldt_two, vonMangoldt_four, sigma_one_one, sigma_one_two, sigma_one_four,
        Nat.cast_ofNat, Nat.cast_one]
  ring

end ClassicalRH.Confluence.CombEval
