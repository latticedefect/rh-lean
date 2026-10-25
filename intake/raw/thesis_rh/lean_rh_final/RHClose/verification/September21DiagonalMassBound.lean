import RHClose.BrandtEichlerTrace

/-!
The Brandt trace diagonal carries the full Eichler mass.

`BrandtEichlerTrace.waveTraceProduct_eq_mass_add_class` gives
`Tr(T_m T_n) = Σ_{d | gcd m n} d (mass p (mn/d²) + class p (mn/d²))`, with
`massTerm p N = (p-1)/12` exactly on squares.

On the DIAGONAL `m = n` the divisor `d = m` is always present and sends
`mn/d² = 1`, a square, so the diagonal always contains `m·(p-1)/12`.
A coprime OFF-diagonal pair has only `d = 1`, hence at most
`(p-1)/12 + class`. The diagonal therefore exceeds each coprime off-diagonal
mass by the factor `m`.

Every term in the divisor sum is nonnegative because the Hurwitz class number
is a sum of positive reduced-form weights and `(1 - χ_p(-N))/2 ∈ [0,1]`.

This file proves the diagonal lower bound. It does not compare the whole Gram
and proves no gap.
-/

namespace RHClose.Verification.DiagonalMassBound

open Finset RHClose.BrandtEichlerTrace RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch

theorem reducedFormWeight_nonneg (a b c : ℤ) : 0 ≤ reducedFormWeight a b c := by
  unfold reducedFormWeight
  split_ifs <;> norm_num

theorem hurwitzClassNumber_nonneg (N : ℕ) : 0 ≤ hurwitzClassNumber N := by
  unfold hurwitzClassNumber
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs
  · exact reducedFormWeight_nonneg _ _ _
  · exact le_refl 0

theorem levelHurwitz_nonneg {p : ℕ} (hp : 1 ≤ p) (N : ℕ) :
    0 ≤ levelHurwitz p N := by
  unfold levelHurwitz
  split_ifs with h
  · have : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  · have hH := hurwitzClassNumber_nonneg N
    have hj : (jacobiSym (-(N : ℤ)) p : ℚ) ≤ 1 := by
      rcases jacobiSym.trichotomy (-(N : ℤ)) p with h | h | h <;> rw [h] <;> norm_num
    nlinarith [hH]

theorem classTerm_nonneg {p : ℕ} (hp : 1 ≤ p) (N : ℕ) : 0 ≤ classTerm p N := by
  unfold classTerm
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact_mod_cast levelHurwitz_nonneg hp _
  · exact le_refl 0

theorem massTerm_nonneg {p : ℕ} (hp : 1 ≤ p) (N : ℕ) : 0 ≤ massTerm p N := by
  unfold massTerm
  split_ifs
  · have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  · exact le_refl 0

theorem massTerm_one {p : ℕ} : massTerm p 1 = ((p : ℝ) - 1) / 12 := by
  unfold massTerm
  rw [if_pos ⟨1, by norm_num⟩]

/-- **The diagonal carries the full mass.** -/
theorem diagonal_waveTraceProduct_ge {H p : ℕ} (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) {m : ℕ} (hm : 0 < m)
    (hmp : Nat.Coprime m p) (hp : 1 ≤ p) :
    (m : ℝ) * (((p : ℝ) - 1) / 12) ≤ waveTraceProduct S m m := by
  rw [waveTraceProduct_eq_mass_add_class S hE hm hm hmp hmp]
  have hnonneg : ∀ d ∈ (Nat.gcd m m).divisors,
      0 ≤ (d : ℝ) * (massTerm p (m * m / d ^ 2) + classTerm p (m * m / d ^ 2)) := by
    intro d _
    exact mul_nonneg (Nat.cast_nonneg d)
      (add_nonneg (massTerm_nonneg hp _) (classTerm_nonneg hp _))
  have hmem : m ∈ (Nat.gcd m m).divisors := by
    rw [Nat.gcd_self]
    exact Nat.mem_divisors_self m hm.ne'
  have hsingle := Finset.single_le_sum hnonneg hmem
  have hsimp : (m : ℝ) * (massTerm p (m * m / m ^ 2) + classTerm p (m * m / m ^ 2)) =
      (m : ℝ) * (((p : ℝ) - 1) / 12 + classTerm p 1) := by
    have hone : m * m / m ^ 2 = 1 := by
      rw [sq]; exact Nat.div_self (Nat.mul_pos hm hm)
    rw [hone, massTerm_one]
  rw [hsimp] at hsingle
  have hcl : 0 ≤ classTerm p 1 := classTerm_nonneg hp 1
  nlinarith [Nat.cast_nonneg (α := ℝ) m, hsingle, hcl]

end RHClose.Verification.DiagonalMassBound

#print axioms RHClose.Verification.DiagonalMassBound.levelHurwitz_nonneg
#print axioms RHClose.Verification.DiagonalMassBound.diagonal_waveTraceProduct_ge
