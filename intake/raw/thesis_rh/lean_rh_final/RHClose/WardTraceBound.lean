import RHClose.CompleteWaveTraceStitch

/-!
# Trace domination from the carrier's Ward law

Nonnegative Hecke entries and their row sums bound trace products without
an Eichler class-number formula. With a uniform normalized rank bound this
gives a polynomial majorant for a moving-support tail. It does not prove
the fixed-index trace limit.
-/

namespace RHClose.WardTraceBound

open Matrix RHClose.HeckeLOperator RHClose.InvoluteQToP
open RHClose.InvolutedBornWave RHClose.CompleteWaveTraceStitch
open scoped BigOperators

noncomputable section

theorem sigma_one_le_sq (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc
    ∑ d ∈ n.divisors, d ≤ ∑ _d ∈ n.divisors, n := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
        (Nat.mem_divisors.mp hd).1
    _ = n.divisors.card * n := by simp
    _ ≤ n * n := Nat.mul_le_mul_right n (Nat.card_divisors_le_self n)
    _ = n ^ 2 := by ring

theorem waveTraceProduct_nonneg {H p : ℕ}
    (S : InvolutedHeckeTower H p) (m n : ℕ) :
    0 ≤ waveTraceProduct S m n := by
  unfold waveTraceProduct Matrix.trace Matrix.diag
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg
  · change 0 ≤ ((S.toHeckeTower.T m i j : ℤ) : ℝ)
    exact_mod_cast S.toHeckeTower.nonneg m i j
  · change 0 ≤ ((S.toHeckeTower.T n j i : ℤ) : ℝ)
    exact_mod_cast S.toHeckeTower.nonneg n j i

/-- The trace sees at most the entire row mass at each vertex. -/
theorem waveTraceProduct_le_rank_sigma {H p : ℕ}
    (S : InvolutedHeckeTower H p) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    waveTraceProduct S m n ≤
      (H : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) *
        (ArithmeticFunction.sigma 1 n : ℝ) := by
  have hrow (i : Fin H) :
      ∑ j, realHeckeMatrix S m i j = (ArithmeticFunction.sigma 1 m : ℝ) := by
    change ∑ j, ((S.toHeckeTower.T m i j : ℤ) : ℝ) = _
    exact_mod_cast row_sum_eq_sigma S.toHeckeTower m hm hmp i
  have hentry (i j : Fin H) :
      realHeckeMatrix S n j i ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
    change ((S.toHeckeTower.T n j i : ℤ) : ℝ) ≤ _
    exact_mod_cast entry_le_sigma S.toHeckeTower n hn hnp j i
  calc
    waveTraceProduct S m n ≤
        ∑ i : Fin H, ∑ j : Fin H,
          realHeckeMatrix S m i j * (ArithmeticFunction.sigma 1 n : ℝ) := by
      unfold waveTraceProduct Matrix.trace Matrix.diag
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.mul_apply]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hentry i j)
        (by
          change 0 ≤ ((S.toHeckeTower.T m i j : ℤ) : ℝ)
          exact_mod_cast S.toHeckeTower.nonneg m i j)
    _ = _ := by simp_rw [← Finset.sum_mul, hrow]; simp

/-- The only level-dependent input for this domination is the rank ratio.
No class-number trace law is assumed. -/
theorem normalized_waveTraceProduct_le {H p : ℕ}
    (S : InvolutedHeckeTower H p) {m n : ℕ} {C : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p)
    (hC : 0 ≤ C) (hRank : (12 / ((p : ℝ) - 1)) * H ≤ C) :
    |(12 / ((p : ℝ) - 1)) * waveTraceProduct S m n| ≤
      C * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast S.level_prime.one_lt
  have hden : 0 < (p : ℝ) - 1 := sub_pos.mpr hp
  have hfac : 0 ≤ (12 : ℝ) / ((p : ℝ) - 1) := by positivity
  rw [abs_of_nonneg (mul_nonneg hfac (waveTraceProduct_nonneg S m n))]
  have hsm : (ArithmeticFunction.sigma 1 m : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast sigma_one_le_sq m
  have hsn : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast sigma_one_le_sq n
  calc
    (12 / ((p : ℝ) - 1)) * waveTraceProduct S m n ≤
        (12 / ((p : ℝ) - 1)) *
          ((H : ℝ) * (ArithmeticFunction.sigma 1 m : ℝ) *
            (ArithmeticFunction.sigma 1 n : ℝ)) :=
      mul_le_mul_of_nonneg_left (waveTraceProduct_le_rank_sigma S hm hn hmp hnp) hfac
    _ = ((12 / ((p : ℝ) - 1)) * H) *
        (ArithmeticFunction.sigma 1 m : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) := by ring
    _ ≤ C * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by gcongr

end
end RHClose.WardTraceBound

#print axioms RHClose.WardTraceBound.waveTraceProduct_le_rank_sigma
#print axioms RHClose.WardTraceBound.normalized_waveTraceProduct_le
