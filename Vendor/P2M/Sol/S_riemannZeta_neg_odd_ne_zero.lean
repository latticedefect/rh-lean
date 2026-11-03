import Mathlib
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_riemannZeta_neg_odd_ne_zero -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)

open Complex

theorem solution (n : ℕ) (hn : Odd n) : riemannZeta (-(n : ℂ)) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : k + 1 ≠ 0 := by omega
  have hzpos : riemannZeta ((2 * (k + 1) : ℕ) : ℂ) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    change 1 ≤ ((2 * (k + 1) : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ 2 * (k + 1) by omega)
  have hb : (bernoulli (2 * (k + 1)) : ℂ) ≠ 0 := by
    intro hb
    apply hzpos
    have hcast : (((2 * (k + 1) : ℕ) : ℂ)) = 2 * (k + 1) := by norm_num
    rw [hcast]
    have hf := riemannZeta_two_mul_nat (k := k + 1) hk
    norm_num [Nat.cast_add] at hf
    rw [hf]
    simp [hb]
  rw [riemannZeta_neg_nat_eq_bernoulli]
  apply div_ne_zero
  · apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · convert hb using 1 <;> ring
  · intro hzero
    have hre := congrArg Complex.re hzero
    norm_num at hre
    have hk0 : (0 : ℝ) ≤ k := by positivity
    linarith
