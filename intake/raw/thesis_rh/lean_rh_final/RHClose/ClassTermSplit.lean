import RHClose.BrandtSerreTrace

/-!
# ClassTermSplit -- the class term is Eisenstein half minus cuspidal half

`BrandtEichlerTrace.classTerm p N = ∑_{s² < 4N} H_p(4N − s²)` with
`H_p(M) = H(M)·(1 − (−M | p))/2` for `M > 0`.  Every index in that sum has `s² < 4N`,
so `M = 4N − s² > 0` and the positive branch of `levelHurwitz` applies at every term.
Splitting the factor `(1 − χ)/2` termwise gives, with no arithmetic input at all,

`classTerm p N = (untwistedClassSum N − twistedClassSum p N) / 2`,

where

`untwistedClassSum N = ∑_{s² < 4N} H(4N − s²)`,
`twistedClassSum p N = ∑_{s² < 4N} H(4N − s²) · (−(4N − s²) | p)`.

The two halves are different objects:

* the UNTWISTED half is level-free and classical.  Kronecker–Hurwitz reads
  `∑_{s² ≤ 4N} H(4N − s²) = 2σ₁(N) − ∑_{d ∣ N} min(d, N/d)`, so once the boundary terms
  `s² = 4N` are separated this half is an explicit divisor sum — Eisenstein size, `≍ N`.
  In this tree it is kernel-proved at instances `n = 1..5`
  (`ClassicalRH.Confluence.ClassNumberComb.kh_one` … `kh_five`, receipt 118, exact 60/60)
  and is NOT yet a general theorem;
* the TWISTED half carries the Legendre character of the level.  It is the cuspidal part,
  the one Deligne bounds and the one the horizon question is actually about.

So this file is the place where the class remainder of `BrandtClassRemainder` divides into a
half that classical arithmetic evaluates and a half that does not.  Proving the general
Kronecker–Hurwitz identity would discharge the first half entirely.

NOT proved here: Kronecker–Hurwitz in general, any bound on the twisted half, or any limit.
-/

namespace RHClose.ClassTermSplit

open scoped BigOperators
open RHClose.BrandtEichlerTrace

noncomputable section

/-- The level-free half: Hurwitz class numbers along the Eichler comb. -/
def untwistedClassSum (N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
    if s ^ 2 < 4 * (N : ℤ) then ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) else 0

/-- The level-twisted half: the same comb against the Legendre character of the level. -/
def twistedClassSum (p N : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(2 * (N : ℤ))) (2 * N),
    if s ^ 2 < 4 * (N : ℤ) then
      ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) *
        ((jacobiSym (-((4 * N - s.natAbs ^ 2 : ℕ) : ℤ)) p : ℤ) : ℝ)
    else 0

/-- **The split.**  Pure algebra from `levelHurwitz`: on the range `s² < 4N` the argument
`4N − s²` is positive, so the positive branch applies at every term. -/
theorem classTerm_eq_half_untwisted_sub_half_twisted (p N : ℕ) :
    classTerm p N = untwistedClassSum N / 2 - twistedClassSum p N / 2 := by
  unfold classTerm untwistedClassSum twistedClassSum
  rw [div_sub_div_same, ← Finset.sum_sub_distrib]
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · -- the class-number argument is positive here, so `levelHurwitz` takes its `M > 0` branch
    have h2 : ((s.natAbs : ℤ)) ^ 2 < 4 * (N : ℤ) := by rw [Int.natAbs_sq]; exact h
    have hlt : s.natAbs ^ 2 < 4 * N := by exact_mod_cast h2
    have hM : 4 * N - s.natAbs ^ 2 ≠ 0 := by omega
    unfold levelHurwitz
    rw [if_neg hM]
    push_cast
    ring
  · ring

/-- The untwisted half is nonnegative: Hurwitz class numbers are. -/
theorem untwistedClassSum_nonneg (N : ℕ) : 0 ≤ untwistedClassSum N := by
  unfold untwistedClassSum
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs with h
  · have hnn : (0 : ℚ) ≤ hurwitzClassNumber (4 * N - s.natAbs ^ 2) :=
      RHClose.BrandtSerreTrace.hurwitzClassNumber_nonneg _
    exact_mod_cast hnn
  · exact le_rfl

/-- The twisted half is dominated by the untwisted one, termwise: the Legendre symbol has
absolute value at most `1`. -/
theorem abs_twistedClassSum_le (p N : ℕ) : |twistedClassSum p N| ≤ untwistedClassSum N := by
  unfold twistedClassSum untwistedClassSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  split_ifs with h
  · have hnn : (0 : ℚ) ≤ hurwitzClassNumber (4 * N - s.natAbs ^ 2) :=
      RHClose.BrandtSerreTrace.hurwitzClassNumber_nonneg _
    have hH : (0 : ℝ) ≤ ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) := by
      exact_mod_cast hnn
    have hchi : |((jacobiSym (-((4 * N - s.natAbs ^ 2 : ℕ) : ℤ)) p : ℤ) : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy (-((4 * N - s.natAbs ^ 2 : ℕ) : ℤ)) p with h | h | h <;>
        rw [h] <;> norm_num
    rw [abs_mul, abs_of_nonneg hH]
    calc
      ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) *
          |((jacobiSym (-((4 * N - s.natAbs ^ 2 : ℕ) : ℤ)) p : ℤ) : ℝ)| ≤
          ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hchi hH
      _ = ((hurwitzClassNumber (4 * N - s.natAbs ^ 2) : ℚ) : ℝ) := by ring
  · simp

/-- **Both signs of the class term, from the two halves.**  `classTerm` lies between `0` and
`untwistedClassSum N`: the twisted half can at most cancel the untwisted one, never exceed it. -/
theorem classTerm_nonneg_le_untwisted (p N : ℕ) :
    0 ≤ classTerm p N ∧ classTerm p N ≤ untwistedClassSum N := by
  have hsplit := classTerm_eq_half_untwisted_sub_half_twisted p N
  have hle := abs_twistedClassSum_le p N
  have habs := abs_le.mp hle
  constructor
  · rw [hsplit]; linarith [habs.1]
  · rw [hsplit]
    have hnn := untwistedClassSum_nonneg N
    linarith [habs.2, hnn]

#print axioms classTerm_eq_half_untwisted_sub_half_twisted
#print axioms untwistedClassSum_nonneg
#print axioms abs_twistedClassSum_le
#print axioms classTerm_nonneg_le_untwisted

end

end RHClose.ClassTermSplit
