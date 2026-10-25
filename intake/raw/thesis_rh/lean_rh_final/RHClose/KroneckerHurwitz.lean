import RHClose.ClassTermSplit
import ClassicalRH.Confluence.RamanujanAnnihilator

/-!
# KroneckerHurwitz -- the Eisenstein half of the class term, named and reduced

`ClassTermSplit` divides `classTerm p N` into a level-free half and a character-twisted half.
This file states the classical identity that evaluates the level-free half, in the tree's own
objects, and proves everything that follows from it.

The classical Kronecker–Hurwitz relation is

`∑_{s² ≤ 4N} H(4N − s²) = ∑_{d ∣ N} max(d, N/d)`,   `H(0) = −1/12`.

Two adjustments put it in our objects:

* `BrandtEichlerTrace.hurwitzClassNumber 0 = 0` by construction (its outer sum runs over
  `Finset.Icc 1 0 = ∅`), where the classical convention has `−1/12`;
* `untwistedClassSum` sums strictly over `s² < 4N`, the boundary `s² = 4N` living in `massTerm`.

The boundary occurs exactly when `N` is a perfect square, at `s = ±2√N`, contributing
`2 · (−1/12) = −1/6` classically.  So in our objects the identity reads

`untwistedClassSum N = maxDivisorSum N + 1/6 · [N a square]`,

which is `KroneckerHurwitz` below.  Hand check at `N = 4` against the tree's own table
(`ClassNumberComb.hurwitzH`): the comb is `1 + 4/3 + 2 + 3/2 + 2 + 4/3 + 1 = 61/6` and
`max(1,4) + max(2,2) + max(4,1) = 10`, differing by exactly `1/6`.

What is PROVED here: that `KroneckerHurwitz` makes the Eisenstein half of every class term an
explicit divisor sum, with the resulting two-sided bound on `classTerm`; and that
`maxDivisorSum` is the complement of `λ` in `2σ₁`, standing on the proved
`RamanujanAnnihilator.min_add_max_divisor_sum`.

What is NOT proved here: `KroneckerHurwitz` itself.  It is receipted numerically (receipt 118,
exact 60/60) and kernel-proved at instances `n = 1..5` in
`ClassicalRH.Confluence.ClassNumberComb.kh_one … kh_five`, but no general proof exists in this
tree, in `ClassicalRH/`, in `RiemannHypothesis/`, or in Mathlib (whose "Hurwitz" is the Hurwitz
zeta function, unrelated), and none in the SpherePacking corpus.  The classical proofs go through
the Eichler–Selberg trace formula on `SL₂(ℤ)` with `dim S₂ = 0`, or through Zagier's weight-3/2
Eisenstein series; an elementary route counts `SL₂(ℤ)`-orbits of integer matrices of determinant
`N`, which is what `ClassicalRH.Confluence.OrbitCensus` begins.
-/

namespace RHClose.KroneckerHurwitz

open scoped BigOperators
open RHClose.BrandtEichlerTrace
open RHClose.ClassTermSplit

noncomputable section

/-- The divisor kernel complementary to `λ`: `∑_{d ∣ N} max(d, N/d)`. -/
def maxDivisorSum (N : ℕ) : ℝ :=
  ∑ d ∈ N.divisors, (max d (N / d) : ℝ)

/-- The `λ` kernel: `∑_{d ∣ N} min(d, N/d)`. -/
def minDivisorSum (N : ℕ) : ℝ :=
  ∑ d ∈ N.divisors, (min d (N / d) : ℝ)

/-- **The two kernels partition `2σ₁`.**  Standing on the proved
`RamanujanAnnihilator.min_add_max_divisor_sum` (`min + max = d + N/d`, and `d ↦ N/d` permutes the
divisors). -/
theorem minDivisorSum_add_maxDivisorSum (N : ℕ) (hN : 0 < N) :
    minDivisorSum N + maxDivisorSum N = 2 * ∑ d ∈ N.divisors, (d : ℝ) := by
  unfold minDivisorSum maxDivisorSum
  have h := ClassicalRH.Confluence.RamanujanAnnihilator.min_add_max_divisor_sum N hN
  have hcast : ((∑ d ∈ N.divisors, (min d (N / d) + max d (N / d)) : ℕ) : ℝ) =
      ((2 * ∑ d ∈ N.divisors, d : ℕ) : ℝ) := by exact_mod_cast congrArg _ h
  push_cast at hcast
  rw [← Finset.sum_add_distrib]
  exact hcast

/-- Both kernels are nonnegative. -/
theorem maxDivisorSum_nonneg (N : ℕ) : 0 ≤ maxDivisorSum N := by
  unfold maxDivisorSum
  exact Finset.sum_nonneg fun d _ => by positivity

/-- **The Kronecker–Hurwitz relation, in this tree's objects.**  Receipted numerically
(receipt 118, exact 60/60) and kernel-proved at `n = 1..5` in `ClassNumberComb`; NOT proved in
general anywhere in this tree or in Mathlib. -/
def KroneckerHurwitz : Prop :=
  ∀ N : ℕ, 0 < N →
    untwistedClassSum N = maxDivisorSum N + (if IsSquare N then (1 : ℝ) / 6 else 0)

/-- **The Eisenstein half becomes an explicit divisor sum.**  Under Kronecker–Hurwitz the class
term of the Eichler formula is a divisor sum minus the character-twisted comb, with no class
numbers left on the untwisted side. -/
theorem classTerm_eq_of_kroneckerHurwitz (hKH : KroneckerHurwitz) (p N : ℕ) (hN : 0 < N) :
    classTerm p N =
      (maxDivisorSum N + (if IsSquare N then (1 : ℝ) / 6 else 0)) / 2 -
        twistedClassSum p N / 2 := by
  rw [classTerm_eq_half_untwisted_sub_half_twisted, hKH N hN]

/-- **Two-sided bound on the class term under Kronecker–Hurwitz.**  The twisted comb can cancel
the Eisenstein half but never exceed it, so every class term lies between `0` and an explicit
divisor sum. -/
theorem classTerm_le_maxDivisorSum_of_kroneckerHurwitz (hKH : KroneckerHurwitz) (p N : ℕ)
    (hN : 0 < N) :
    0 ≤ classTerm p N ∧
      classTerm p N ≤ maxDivisorSum N + (if IsSquare N then (1 : ℝ) / 6 else 0) := by
  have hbase := classTerm_nonneg_le_untwisted p N
  rw [hKH N hN] at hbase
  exact hbase

/-- Under Kronecker–Hurwitz the class term is bounded by `2σ₁(N)`: the explicit kernel
`maxDivisorSum` is at most `2σ₁` because `minDivisorSum` is nonnegative. -/
theorem classTerm_le_two_sigma_of_kroneckerHurwitz (hKH : KroneckerHurwitz) (p N : ℕ)
    (hN : 0 < N) :
    classTerm p N ≤ 2 * (∑ d ∈ N.divisors, (d : ℝ)) + (1 : ℝ) / 6 := by
  have hb := (classTerm_le_maxDivisorSum_of_kroneckerHurwitz hKH p N hN).2
  have hsplit := minDivisorSum_add_maxDivisorSum N hN
  have hmin : 0 ≤ minDivisorSum N := by
    unfold minDivisorSum
    exact Finset.sum_nonneg fun d _ => by positivity
  have hmax : maxDivisorSum N ≤ 2 * ∑ d ∈ N.divisors, (d : ℝ) := by linarith
  by_cases hsq : IsSquare N
  · rw [if_pos hsq] at hb; linarith
  · rw [if_neg hsq] at hb; linarith

#print axioms minDivisorSum_add_maxDivisorSum
#print axioms maxDivisorSum_nonneg
#print axioms classTerm_eq_of_kroneckerHurwitz
#print axioms classTerm_le_maxDivisorSum_of_kroneckerHurwitz
#print axioms classTerm_le_two_sigma_of_kroneckerHurwitz

end

end RHClose.KroneckerHurwitz
