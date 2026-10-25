import RHClose.TermKDerivBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Brick 4d: every derivative of `archKernel`, bounded

`archKernel τ = archKernel 0 + T(τ)`, `T = ∑ₙ termK n` (`LevyEnergy.archKernel_series`). The derivative series
`∑ₙ −Re G₁ₙ` has summable uniform bounds `1/(2αₙ²)` (`TermKDerivBounds.abs_f_le`), so `T' = ∑ₙ −Re G₁ₙ`
(`hasDerivAt_tsum`); each `−Re G₁ₙ` is smooth with `iteratedDeriv k (Re G₁ₙ) = Re Gₖ₊₁ₙ` and summable uniform bounds
`(k+1)!/(2^{k+1} αₙ^{k+2})`, so `iteratedFDeriv_tsum_apply` bounds all derivatives of `T'`. With
`∑ₙ (n+¼)^{−(k+2)} ≤ 4^{k+2} + 2`: **`|iteratedDeriv (k+1) archKernel τ| ≤ (k+1)!(4^{k+2} + 2)/2^{k+1}`** for every
real `τ` (`abs_iteratedDeriv_archKernel_le`).

Reuse: `TermKDerivBounds` (`f`, `hasDerivAt_f`, `abs_f_le`, `termK_eq_re`); Mathlib `hasDerivAt_tsum`,
`iteratedFDeriv_tsum_apply`, `norm_iteratedFDeriv_eq_norm_iteratedDeriv`, `hasSum_zeta_two`, `Real.pi_lt_d2`.
-/

namespace RHClose.ArchKernelDerivBounds

open RiemannHypothesis RiemannHypothesis.LevyEnergy RHClose.TermKDerivBounds
open scoped Nat

noncomputable section

/-- `αₙ = n + ¼`. -/
def α (n : ℕ) : ℝ := (n : ℝ) + 1 / 4

theorem α_pos (n : ℕ) : 0 < α n := by unfold α; positivity

theorem iteratedDeriv_f_shift (n j k : ℕ) : iteratedDeriv k (f (α n) j) = f (α n) (j + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext τ
    rw [← add_assoc]; exact (hasDerivAt_f (α_pos n) (j + k) τ).deriv

theorem contDiff_f (n j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f (α n) j) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ => by
    rw [iteratedDeriv_f_shift]; exact fun τ => (hasDerivAt_f (α_pos n) (j + m) τ).differentiableAt

theorem one_div_α_pow_le (k n : ℕ) : 1 / α n ^ (k + 2) ≤ 4 ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hA : ((n : ℝ) + 1) / 4 ≤ α n := by unfold α; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hpow : (((n : ℝ) + 1) / 4) ^ (k + 2) ≤ α n ^ (k + 2) := pow_le_pow_left₀ (by positivity) hA _
  have h2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ hn1 (by omega)
  rw [div_pow] at hpow
  calc 1 / α n ^ (k + 2) ≤ 1 / (((n : ℝ) + 1) ^ (k + 2) / 4 ^ (k + 2)) :=
        one_div_le_one_div_of_le (by positivity) hpow
    _ = 4 ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ (k + 2)) := by field_simp
    _ ≤ 4 ^ (k + 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) h2

theorem hasSum_inv_succ_sq : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr hasSum_zeta_two
  simpa using h

theorem summable_α_pow (k : ℕ) : Summable fun n : ℕ => 1 / α n ^ (k + 2) :=
  Summable.of_nonneg_of_le (fun n => by have := α_pos n; positivity) (one_div_α_pow_le k)
    (hasSum_inv_succ_sq.summable.mul_left _)

theorem tsum_α_pow_le (k : ℕ) : ∑' n : ℕ, 1 / α n ^ (k + 2) ≤ 4 ^ (k + 2) + 2 := by
  rw [(summable_α_pow k).tsum_eq_zero_add]
  have h0 : 1 / α 0 ^ (k + 2) = 4 ^ (k + 2) := by unfold α; simp [inv_pow]
  rw [h0]
  have hle : ∀ n : ℕ, 1 / α (n + 1) ^ (k + 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hA : (n : ℝ) + 1 ≤ α (n + 1) := by unfold α; push_cast; linarith
    have : ((n : ℝ) + 1) ^ 2 ≤ α (n + 1) ^ (k + 2) :=
      calc ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ h1 (by omega)
        _ ≤ α (n + 1) ^ (k + 2) := pow_le_pow_left₀ (by positivity) hA _
    exact one_div_le_one_div_of_le (by positivity) this
  have hs : HasSum (fun n : ℕ => 1 / α (n + 1) ^ (k + 2)) (∑' n : ℕ, 1 / α (n + 1) ^ (k + 2)) :=
    ((summable_nat_add_iff 1).mpr (summable_α_pow k)).hasSum
  have hle' := hasSum_le hle hs hasSum_inv_succ_sq
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  linarith

theorem hasDerivAt_termK (n : ℕ) (τ : ℝ) :
    HasDerivAt (fun τ => termK n τ) (-f (α n) 1 τ) τ := by
  have h := (hasDerivAt_f (α_pos n) 0 τ).const_sub (1 / α n)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  exact termK_eq_re n x

theorem abs_f_one_le (n : ℕ) (τ : ℝ) : ‖-f (α n) 1 τ‖ ≤ 1 / 2 * (1 / α n ^ 2) := by
  rw [norm_neg, Real.norm_eq_abs]
  have := abs_f_le (α_pos n) 1 τ
  simpa [one_div, mul_comm] using this

/-- The derivative of `archKernel`. -/
theorem deriv_archKernel : deriv archKernel = fun τ => ∑' n : ℕ, -f (α n) 1 τ := by
  have hA : archKernel = fun τ => archKernel 0 + ∑' n : ℕ, termK n τ := funext archKernel_series
  have hs : Summable fun n : ℕ => 1 / 2 * (1 / α n ^ 2) := (summable_α_pow 0).mul_left _
  funext τ
  have hT := hasDerivAt_tsum hs (fun n y => hasDerivAt_termK n y) (fun n y => abs_f_one_le n y)
    (summable_termK 0) τ
  rw [hA]
  exact (hT.const_add (archKernel 0)).deriv

/-- **Every derivative of `archKernel` is bounded, uniformly in `τ`.** -/
theorem abs_iteratedDeriv_archKernel_le (k : ℕ) (τ : ℝ) :
    |iteratedDeriv (k + 1) archKernel τ| ≤ (k + 1)! * (4 ^ (k + 2) + 2) / 2 ^ (k + 1) := by
  rw [iteratedDeriv_succ', deriv_archKernel]
  have hcd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun τ => -f (α n) 1 τ) := fun n => (contDiff_f n 1).neg
  have hvs : ∀ j : ℕ, (j : ℕ∞) ≤ ⊤ →
      Summable (fun n : ℕ => ((j + 1)! : ℝ) / 2 ^ (j + 1) * (1 / α n ^ (j + 2))) :=
    fun j _ => (summable_α_pow j).mul_left _
  have hbd : ∀ (j n : ℕ) (x : ℝ), (j : ℕ∞) ≤ ⊤ →
      ‖iteratedFDeriv ℝ j (fun τ => -f (α n) 1 τ) x‖ ≤ ((j + 1)! : ℝ) / 2 ^ (j + 1) * (1 / α n ^ (j + 2)) := by
    intro j n x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg, iteratedDeriv_f_shift,
      norm_neg, Real.norm_eq_abs, show 1 + j = j + 1 by ring]
    have := abs_f_le (α_pos n) (j + 1) x
    have hα := α_pos n
    calc |f (α n) (j + 1) x| ≤ (j + 1)! / (2 ^ (j + 1) * α n ^ (j + 1 + 1)) := this
      _ = ((j + 1)! : ℝ) / 2 ^ (j + 1) * (1 / α n ^ (j + 2)) := by field_simp
  have heq := iteratedFDeriv_tsum_apply hcd hvs hbd (k := k) le_top τ
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, heq]
  have hsum : Summable fun n : ℕ => ‖iteratedFDeriv ℝ k (fun τ => -f (α n) 1 τ) τ‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hbd k n τ le_top) (hvs k le_top)
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine (hasSum_le (fun n => hbd k n τ le_top) hsum.hasSum (hvs k le_top).hasSum).trans ?_
  rw [tsum_mul_left]
  have := tsum_α_pow_le k
  calc ((k + 1)! : ℝ) / 2 ^ (k + 1) * ∑' n : ℕ, 1 / α n ^ (k + 2)
      ≤ ((k + 1)! : ℝ) / 2 ^ (k + 1) * (4 ^ (k + 2) + 2) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = (k + 1)! * (4 ^ (k + 2) + 2) / 2 ^ (k + 1) := by ring

end
end RHClose.ArchKernelDerivBounds

#print axioms RHClose.ArchKernelDerivBounds.tsum_α_pow_le
#print axioms RHClose.ArchKernelDerivBounds.deriv_archKernel
#print axioms RHClose.ArchKernelDerivBounds.abs_iteratedDeriv_archKernel_le
