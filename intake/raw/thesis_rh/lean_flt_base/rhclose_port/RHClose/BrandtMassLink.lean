import RHClose.BrandtEichlerTrace
import RHClose.BrandtMassInner

/-!
# BrandtMassLink -- the mass part of a Brandt trace product is the mass inner product

Under `BrandtEichlerTrace.EichlerTraceTower`,

`tr(T_m T_n) = (p−1)/12 · massInner m n + ∑_{d ∣ gcd(m,n)} d · classTerm p (mn/d²)`.

The first summand is the Brandt mass inner product of `BrandtMassInner` (diagonal `σ₁(n)`,
Plancherel-orthogonal elements `T_{q^a} − T_{q^{a−2}}`); the second collects the
class-number fluctuations.
-/

namespace RHClose.BrandtMassLink

open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.BrandtEichlerTrace
open RHClose.BrandtMassInner

noncomputable section

/-- The divisor sum of mass terms is `(p−1)/12` times the mass inner product. -/
theorem sum_massTerm_eq_massInner (p m n : ℕ) :
    ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * massTerm p (m * n / d ^ 2) =
      ((p : ℝ) - 1) / 12 * (massInner m n : ℝ) := by
  unfold massTerm massInner
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : IsSquare (m * n / d ^ 2)
  · simp [h]; ring
  · simp [h]

/-- **Mass + class decomposition of a Brandt trace product.** -/
theorem waveTraceProduct_eq_massInner_add_class {H p : ℕ} (S : InvolutedHeckeTower H p)
    (hE : EichlerTraceTower S) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    waveTraceProduct S m n =
      ((p : ℝ) - 1) / 12 * (massInner m n : ℝ) +
        ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * classTerm p (m * n / d ^ 2) := by
  rw [waveTraceProduct_eq_mass_add_class S hE hm hn hmp hnp]
  simp only [mul_add]
  rw [Finset.sum_add_distrib, sum_massTerm_eq_massInner]

#print axioms sum_massTerm_eq_massInner
#print axioms waveTraceProduct_eq_massInner_add_class

end

end RHClose.BrandtMassLink
