import RiemannHypothesis.DirichletCancel
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prime weights recovered from Ward arithmetic in golden-depth units

`depth n = log n / log φ` is additive under multiplication of positive
indices. Möbius inversion of this depth extracts the prime-power weights.
The resulting arithmetic function is uniquely determined by the existing
Ward convolution with σ₁. No irrationality of a zeta value is assumed.

Reuse search: `vonMangoldt_mul_sigma`, `sigma_one_cancel`, `moebius_mul_log`,
`goldenDepth`, `rpow_log`, `Lambert` across SpherePacking, Mathlib,
ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd and RHClose.
The producers are Mathlib's `moebius_mul_log_eq_vonMangoldt`, the existing
`CombBridge.vonMangoldt_mul_sigma_one`, and `DirichletCancel.sigma_one_cancel`.
The golden coordinate does not assert that the depths are integers, or
derive a physical spectrum. The prime-energy consumer is in GoldenPrimeEnergy.
-/

namespace RHClose.GoldenPrimeArithmetic

open ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

noncomputable section

def logScale : ℝ := Real.log Real.goldenRatio

theorem logScale_pos : 0 < logScale :=
  Real.log_pos Real.one_lt_goldenRatio

/-- Multiplicative arithmetic height, measured in golden units. -/
def depth : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log (n : ℝ) / logScale, by simp⟩

theorem depth_apply (n : ℕ) : depth n = Real.log (n : ℝ) / logScale := rfl

theorem logScale_mul_depth (n : ℕ) : logScale * depth n = Real.log (n : ℝ) := by
  rw [depth_apply]
  field_simp [logScale_pos.ne']

theorem depth_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    depth (m * n) = depth m + depth n := by
  simp only [depth_apply, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn), add_div]

theorem depth_pow (n k : ℕ) : depth (n ^ k) = (k : ℝ) * depth n := by
  simp only [depth_apply, Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem golden_rpow_mul_depth {n : ℕ} (hn : n ≠ 0) (s : ℝ) :
    Real.goldenRatio ^ (s * depth n) = (n : ℝ) ^ s := by
  rw [Real.rpow_def_of_pos Real.goldenRatio_pos,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  congr 1
  change logScale * (s * depth n) = _
  rw [mul_left_comm, logScale_mul_depth]
  ring

theorem golden_rpow_half_depth {n : ℕ} (hn : n ≠ 0) :
    Real.goldenRatio ^ (depth n / 2) = Real.sqrt (n : ℝ) := by
  rw [show depth n / 2 = (1 / 2 : ℝ) * depth n by ring,
    golden_rpow_mul_depth hn, Real.sqrt_eq_rpow]

/-- Prime extraction by Möbius inversion of the golden depth. -/
def primeWeight : ArithmeticFunction ℝ := (μ : ArithmeticFunction ℝ) * depth

theorem primeWeight_apply (n : ℕ) : primeWeight n = Λ n / logScale := by
  unfold primeWeight
  rw [ArithmeticFunction.mul_apply]
  simp only [depth_apply, ← mul_div_assoc, ← Finset.sum_div]
  have h := congrArg (fun a : ArithmeticFunction ℝ => a n)
    moebius_mul_log_eq_vonMangoldt
  simpa only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply] using
    congrArg (fun a : ℝ => a / logScale) h

theorem logScale_mul_primeWeight (n : ℕ) : logScale * primeWeight n = Λ n := by
  rw [primeWeight_apply]
  field_simp [logScale_pos.ne']

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
  rw [primeWeight_apply]
  exact div_nonneg vonMangoldt_nonneg logScale_pos.le

theorem primeWeight_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    primeWeight (p ^ k) = depth p := by
  rw [primeWeight_apply, vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp]
  rfl

theorem primeWeight_eq_zero_iff (n : ℕ) :
    primeWeight n = 0 ↔ ¬IsPrimePow n := by
  rw [primeWeight_apply, div_eq_zero_iff]
  simp [logScale_pos.ne', vonMangoldt_eq_zero_iff]

/-- The golden prime weights satisfy the actual Ward/divisor convolution. -/
theorem primeWeight_mul_sigma :
    primeWeight * (sigma 1 : ArithmeticFunction ℝ) =
      depth * (pow 1 : ArithmeticFunction ℝ) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, primeWeight_apply, depth_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  have h := congrArg (fun a : ArithmeticFunction ℝ => a n)
    RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one
  simpa only [ArithmeticFunction.mul_apply, ArithmeticFunction.log_apply] using
    congrArg (fun a : ℝ => a / logScale) h

/-- No prime-weight freedom remains once the full Ward convolution is fixed. -/
theorem primeWeight_unique (a : ArithmeticFunction ℝ)
    (ha : a * (sigma 1 : ArithmeticFunction ℝ) =
      depth * (pow 1 : ArithmeticFunction ℝ)) : a = primeWeight :=
  ClassicalRH.Confluence.DirichletCancel.sigma_one_cancel a primeWeight
    (ha.trans primeWeight_mul_sigma.symm)

end
end RHClose.GoldenPrimeArithmetic

#print axioms RHClose.GoldenPrimeArithmetic.golden_rpow_mul_depth
#print axioms RHClose.GoldenPrimeArithmetic.primeWeight_apply
#print axioms RHClose.GoldenPrimeArithmetic.primeWeight_mul_sigma
#print axioms RHClose.GoldenPrimeArithmetic.primeWeight_unique
