import RiemannHypothesis.LevyEnergy
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Brick 4d: every derivative of `termK n`, and its bound `k!/(2^k (n+¼)^{k+1})`

`termK n τ = 1/α − α/(α² + τ²/4) = 1/α − Re((α − iτ/2)⁻¹)` with `α = n + ¼` (`termK_eq_re`). With `c = −i/2`,
`Gₖ(z) = (−1)^k k! c^k (cz + α)^{−1−k}` satisfies `G'ₖ = Gₖ₊₁` (zpow chain rule; `cτ + α ≠ 0` on `ℝ`), and
`HasDerivAt.real_of_complex` carries it to `τ ↦ Re Gₖ(τ)`. Hence `iteratedDeriv k (termK n) = −Re Gₖ` for `k ≥ 1`
(`iteratedDeriv_termK`) and `|iteratedDeriv k (termK n) τ| ≤ k!/(2^k α^{k+1})` for every real `τ`
(`abs_iteratedDeriv_termK_le`) — uniform in `τ` and summable in `n`, as `iteratedFDeriv_tsum` needs.

Reuse: `LevyEnergy.termK`; Mathlib `hasDerivAt_zpow`, `HasDerivAt.real_of_complex`, `iteratedDeriv_succ`.
Shown search: iterated derivative bounds of `termK` / `archKernel` — none in the five trees (the inventory lists
`termK` users: `ArchKernel45`, `Zeta5Archimedean`, `CasimirHinge`, `BandHypotheses299`; none differentiates).
-/

namespace RHClose.TermKDerivBounds

open Complex RiemannHypothesis.LevyEnergy
open scoped Nat

noncomputable section

/-- `c = −i/2`. -/
def cc : ℂ := -(I / 2)

theorem cc_norm : ‖cc‖ = 1 / 2 := by
  unfold cc; rw [norm_neg, norm_div, Complex.norm_I]; norm_num

theorem lin_ne_zero {α : ℝ} (hα : 0 < α) (τ : ℝ) : cc * (τ : ℂ) + (α : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [cc] at this
  linarith

theorem norm_lin_ge {α : ℝ} (hα : 0 < α) (τ : ℝ) : α ≤ ‖cc * (τ : ℂ) + (α : ℂ)‖ := by
  have h : (cc * (τ : ℂ) + (α : ℂ)).re = α := by simp [cc]
  calc α = |(cc * (τ : ℂ) + (α : ℂ)).re| := by rw [h, abs_of_pos hα]
    _ ≤ ‖cc * (τ : ℂ) + (α : ℂ)‖ := Complex.abs_re_le_norm _

/-- `Gₖ(z) = (−1)^k k! c^k (cz + α)^{−1−k}`. -/
def G (α : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (-1) ^ k * (k ! : ℂ) * cc ^ k * (cc * z + α) ^ (-1 - (k : ℤ))

theorem hasDerivAt_G {α : ℝ} (hα : 0 < α) (k : ℕ) (τ : ℝ) :
    HasDerivAt (G α k) (G α (k + 1) τ) (τ : ℂ) := by
  have hne := lin_ne_zero hα τ
  have hlin : HasDerivAt (fun z : ℂ => cc * z + α) cc (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul cc).add_const (α : ℂ)
  have hpow := (hasDerivAt_zpow (-1 - (k : ℤ)) (cc * (τ : ℂ) + α) (Or.inl hne)).comp (τ : ℂ) hlin
  have := hpow.const_mul ((-1) ^ k * (k ! : ℂ) * cc ^ k)
  convert this using 1
  unfold G
  push_cast [Nat.factorial_succ]
  rw [show (-1 - ((k : ℤ) + 1)) = -1 - (k : ℤ) - 1 by ring]
  ring

/-- The real part of `Gₖ` along the real line. -/
def f (α : ℝ) (k : ℕ) (τ : ℝ) : ℝ := (G α k τ).re

theorem hasDerivAt_f {α : ℝ} (hα : 0 < α) (k : ℕ) (τ : ℝ) :
    HasDerivAt (f α k) (f α (k + 1) τ) τ :=
  (hasDerivAt_G hα k τ).real_of_complex

theorem iteratedDeriv_f {α : ℝ} (hα : 0 < α) (k : ℕ) :
    iteratedDeriv k (f α 0) = f α k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext τ
    exact (hasDerivAt_f hα k τ).deriv

theorem abs_f_le {α : ℝ} (hα : 0 < α) (k : ℕ) (τ : ℝ) :
    |f α k τ| ≤ k ! / (2 ^ k * α ^ (k + 1)) := by
  unfold f
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold G
  have hl := norm_lin_ge hα τ
  have hlpos : 0 < ‖cc * (τ : ℂ) + (α : ℂ)‖ := lt_of_lt_of_le hα hl
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, norm_pow, cc_norm, norm_zpow]
  have hz : ‖cc * (τ : ℂ) + (α : ℂ)‖ ^ (-1 - (k : ℤ)) = 1 / ‖cc * (τ : ℂ) + (α : ℂ)‖ ^ (k + 1) := by
    rw [show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div]
  rw [hz]
  have hpow : α ^ (k + 1) ≤ ‖cc * (τ : ℂ) + (α : ℂ)‖ ^ (k + 1) := pow_le_pow_left₀ hα.le hl _
  have hkpos : (0 : ℝ) ≤ k ! := by positivity
  calc (k ! : ℝ) * (1 / 2) ^ k * (1 / ‖cc * (τ : ℂ) + (α : ℂ)‖ ^ (k + 1))
      ≤ (k ! : ℝ) * (1 / 2) ^ k * (1 / α ^ (k + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) hpow
    _ = k ! / (2 ^ k * α ^ (k + 1)) := by rw [one_div_pow]; field_simp

/-- `termK n τ = 1/α − Re((α − iτ/2)⁻¹)`. -/
theorem termK_eq_re (n : ℕ) (τ : ℝ) :
    termK n τ = 1 / ((n : ℝ) + 1 / 4) - f ((n : ℝ) + 1 / 4) 0 τ := by
  unfold termK f G
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Nat.cast_zero,
    sub_zero, Int.reduceNeg, zpow_neg_one]
  have hα : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [Complex.inv_re]
  have hre : (cc * (τ : ℂ) + (((n : ℝ) + 1 / 4 : ℝ) : ℂ)).re = (n : ℝ) + 1 / 4 := by simp [cc]
  have hns : Complex.normSq (cc * (τ : ℂ) + (((n : ℝ) + 1 / 4 : ℝ) : ℂ)) =
      ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 := by
    rw [Complex.normSq_apply]; simp [cc]; ring
  rw [hre, hns]

/-- **Every derivative of `termK n` is bounded by `k!/(2^k (n+¼)^{k+1})`, uniformly in `τ`.** -/
theorem abs_iteratedDeriv_termK_le (n k : ℕ) (hk : 1 ≤ k) (τ : ℝ) :
    |iteratedDeriv k (fun τ => termK n τ) τ| ≤ k ! / (2 ^ k * ((n : ℝ) + 1 / 4) ^ (k + 1)) := by
  have hα : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have hfun : (fun τ => termK n τ) = fun τ => 1 / ((n : ℝ) + 1 / 4) - f ((n : ℝ) + 1 / 4) 0 τ := by
    funext τ; exact termK_eq_re n τ
  rw [hfun, iteratedDeriv_const_sub (by omega), iteratedDeriv_neg, iteratedDeriv_f hα k, abs_neg]
  exact abs_f_le hα k τ

end
end RHClose.TermKDerivBounds

#print axioms RHClose.TermKDerivBounds.iteratedDeriv_f
#print axioms RHClose.TermKDerivBounds.termK_eq_re
#print axioms RHClose.TermKDerivBounds.abs_iteratedDeriv_termK_le
