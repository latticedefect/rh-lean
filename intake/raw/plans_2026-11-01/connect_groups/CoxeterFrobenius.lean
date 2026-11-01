import Mathlib

/-!
# E₁₉₇ Frobenius traces at the E₈ Coxeter primes, recomputed by the kernel (connect_groups, 2026-11-01)
**Source (the thesis, not a copy):** `new-physics/thesis_final/lean/Framework/Brandt/CoxeterFrobenius.lean`, which *assumes*
the traces `a_p = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]` at the first ten primes of `E₁₉₇ = 197a1 : y² + y = x³ − 5x + 4` (Sage)
and does integer arithmetic on them. Here the traces themselves are **recomputed**: `#E(𝔽_p) = 1 + #{(x,y) : y² + y = x³ − 5x + 4}`
by `decide +kernel`, for `p = 2, 3, 5, 7, 11, 13, 17, 19, 23, 29`, and also `#E(𝔽₅₉) = 60` (`a₅₉ = 0`, supersingular, `|A₅| = 60`)
and `#E(𝔽₁₆₇) = 156`.

What follows from them, in Lean:
* the pair products over the Coxeter pairs `(m, 30 − m)`: `[7, 9, −12, 16]`, and `e₁, e₂, e₃ = 13, −156, −1728`;
  **status: integer arithmetic on correct traces; the readings (`b`, `h^∨(F₄)`, `N₊`, `j(ℤ[i])`) are the thesis's
  "identification-grade", i.e. numerology until a mechanism is given**;
* the **order ladder** in characteristic 0 (`OrderLadder.lean`): a Frobenius with `a_p² ∈ {0, p, 2p, 3p, 4p}` has finite projective
  order `2, 3, 4, 6, 1`. Among the ten primes this happens exactly at `p = 2` (`a² = 4 = 2p`) and at `p = 3, 5` (`a = 0`), i.e. at
  the supersingular primes; `a⁴ − 3p a² + p² ≠ 0` for all ten (order 5 would force `√5 ∈ ℚ`).
Mathlib only. Intake (not built).
-/

namespace RH.Connect.CoxeterFrobenius

/-- `#E₁₉₇(𝔽_p)`, projective count: affine points of `y² + y = x³ − 5x + 4` plus the point at infinity. -/
def numPoints (p : ℕ) [NeZero p] : ℕ :=
  1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p => xy.2 ^ 2 + xy.2 = xy.1 ^ 3 - 5 * xy.1 + 4)).card

def aP (p : ℕ) [NeZero p] : ℤ := (p : ℤ) + 1 - numPoints p

theorem traces_first_ten :
    [aP 2, aP 3, aP 5, aP 7, aP 11, aP 13, aP 17, aP 19, aP 23, aP 29] = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7] := by
  decide +kernel

theorem trace_59 : aP 59 = 0 ∧ numPoints 59 = 60 := by decide +kernel

theorem points_167 : numPoints 167 = 156 := by decide +kernel

def coxeterPrimes : List ℤ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
def aE197 : List ℤ := [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7]

/-- Pairing the exponents `m ↔ 30 − m` (the unit exponent `1` carries the trivial trace `1`): the four pair products. -/
theorem coxeter_pair_products :
    [(1 : ℤ) * aE197[9]!, aE197[3]! * aE197[8]!, aE197[4]! * aE197[7]!, aE197[5]! * aE197[6]!] = [7, 9, -12, 16] := by decide

theorem coxeter_sym_functions :
    (9 + (-12) + 16 = (13 : ℤ)) ∧ (9 * (-12) + 9 * 16 + (-12) * 16 = (-156 : ℤ)) ∧ (9 * (-12) * 16 = (-1728 : ℤ)) := by
  decide

/-- `#E(𝔽₁₆₇) = 156` is minus the second symmetric function of the Coxeter pair products (a match of integers). -/
theorem e2_is_minus_points_167 : ((9 : ℤ) * (-12) + 9 * 16 + (-12) * 16) = - (numPoints 167 : ℤ) := by decide +kernel

/-- **The ladder in characteristic 0.** `a_p² ∈ {0, p, 2p, 3p}` (finite projective order 2, 3, 4, 6) happens among the first ten
primes only at `p = 2, 3, 5`; the order-5 equation `a⁴ − 3p a² + p² = 0` never holds. -/
theorem ladder_first_ten :
    (List.zip aE197 coxeterPrimes).map (fun ap : ℤ × ℤ => decide (ap.1 ^ 2 = 0 ∨ ap.1 ^ 2 = ap.2 ∨ ap.1 ^ 2 = 2 * ap.2 ∨
      ap.1 ^ 2 = 3 * ap.2)) = [true, true, true, false, false, false, false, false, false, false] ∧
    (List.zip aE197 coxeterPrimes).all (fun ap : ℤ × ℤ => decide (ap.1 ^ 4 - 3 * ap.2 * ap.1 ^ 2 + ap.2 ^ 2 ≠ 0)) = true := by
  decide

end RH.Connect.CoxeterFrobenius
