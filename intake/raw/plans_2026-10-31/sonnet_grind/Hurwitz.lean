import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Interval

/-!
# `OnoSaad.hurwitzClassNumber` (`noncomputable def ... := sorry`, OnoSaad.lean:43): a genuine definition

NOT a proof of a thesis statement: the source leaves `hurwitzClassNumber (D : ℕ) : ℚ := sorry`
(docstring: "H*(3) = 1/3, H*(4) = 1/2, H*(7) = 1, H*(8) = 1").  Here it is defined by counting reduced
positive definite binary quadratic forms of discriminant `-D` (the standard Hurwitz class number
`H(D)`), computable, and checked against the docstring's values and against the Kronecker-Hurwitz
class number relation `Σ_s H(4n - s²) = 2σ₁(n) - Σ_{d | n} min(d, n/d)` for `n = 1..12`
(by `decide +kernel`, kernel evaluation only).  The other `sorry` defs of OnoSaad.lean / HeckeOperator.lean
(`eichlerSelbergTrace`, `heckeOperator`, `cuspDim`, `brandtMatrix`) need Hecke operators on `S₂(Γ₀(p))`,
which are not in Mathlib; not constructible here.
-/

namespace SonnetGrind

def hurwitzClassNumber (D : ℕ) : ℚ :=
  ∑ a ∈ Finset.Icc (1 : ℕ) D, ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
    if (4 * (a : ℤ)) ∣ (b ^ 2 + (D : ℤ)) then
      (if |b| ≤ (a : ℤ) ∧ (a : ℤ) ≤ (b ^ 2 + (D : ℤ)) / (4 * (a : ℤ)) ∧
          (((b < 0) → (|b| ≠ (a : ℤ) ∧ (a : ℤ) ≠ (b ^ 2 + (D : ℤ)) / (4 * (a : ℤ)))) )
        then (if (a : ℤ) = (b ^ 2 + (D : ℤ)) / (4 * (a : ℤ)) ∧ b = 0 then (1 / 2 : ℚ)
          else if (a : ℤ) = b ∧ (a : ℤ) = (b ^ 2 + (D : ℤ)) / (4 * (a : ℤ)) then (1 / 3 : ℚ)
          else 1)
        else 0)
    else 0

-- the docstring's values
example : hurwitzClassNumber 3 = 1 / 3 := by decide +kernel
example : hurwitzClassNumber 4 = 1 / 2 := by decide +kernel
example : hurwitzClassNumber 7 = 1 := by decide +kernel
example : hurwitzClassNumber 8 = 1 := by decide +kernel
example : hurwitzClassNumber 12 = 4 / 3 := by decide +kernel
example : hurwitzClassNumber 23 = 3 := by decide +kernel
example : hurwitzClassNumber 5 = 0 := by decide +kernel

/-- Kronecker-Hurwitz relation, evaluated (with the standard convention `H(0) = -1/12` supplied at
`s² = 4n`; `hurwitzClassNumber 0 = 0` as a definition). -/
def kroneckerLHS (n : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc (-(2 * n : ℤ)) (2 * n : ℤ),
    if s ^ 2 < 4 * (n : ℤ) then hurwitzClassNumber (4 * (n : ℤ) - s ^ 2).toNat
    else if s ^ 2 = 4 * (n : ℤ) then (-1 / 12 : ℚ) else 0  -- the convention H(0) = -1/12

def kroneckerRHS (n : ℕ) : ℚ :=
  2 * (∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), (d : ℚ))
    - ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ n), ((min d (n / d) : ℕ) : ℚ)

example : kroneckerLHS 1 = kroneckerRHS 1 := by decide +kernel
example : kroneckerLHS 2 = kroneckerRHS 2 := by decide +kernel
example : kroneckerLHS 3 = kroneckerRHS 3 := by decide +kernel
example : kroneckerLHS 4 = kroneckerRHS 4 := by decide +kernel
example : kroneckerLHS 5 = kroneckerRHS 5 := by decide +kernel
example : kroneckerLHS 6 = kroneckerRHS 6 := by decide +kernel
example : kroneckerLHS 7 = kroneckerRHS 7 := by decide +kernel
example : kroneckerLHS 8 = kroneckerRHS 8 := by decide +kernel
example : kroneckerLHS 9 = kroneckerRHS 9 := by decide +kernel
example : kroneckerLHS 10 = kroneckerRHS 10 := by decide +kernel
example : kroneckerLHS 11 = kroneckerRHS 11 := by decide +kernel
example : kroneckerLHS 12 = kroneckerRHS 12 := by decide +kernel

end SonnetGrind
