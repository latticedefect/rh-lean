import RHClose.PolyaPrimeNumberTheorem

/-!
# Moving multiplicative von Mangoldt blocks

Verification receipts and current status are recorded in
`POLYA-PRIME-TAIL-2026-09-06.md`.

For fixed `0 < a < b`, this file packages the von Mangoldt mass in the
multiplicative block `(a exp w, b exp w]`.  Weak PNT makes its mass, divided by
`exp w`, tend to `b-a`, and hence supplies a positive eventual lower bound.
This is moving prime arithmetic only: no Pólya convolution limit, spectral
gap, or RH conclusion is asserted.

Corpus search: `PrimeNumberTheoremAnd/MediumPNT.lean:31-35` gives
`Chebyshev.psi_eq_sum_range`; Mathlib's
`NumberTheory/Chebyshev.lean:86-88` gives `Chebyshev.psi_eq_sum_Icc`;
`RHClose/PoleCombLimit.lean:99-103` already composes the same PNT ratio with
`Real.tendsto_exp_atTop`.  Searches for `multiplicative block`,
`Ioc floor exp`, `psi difference`, and `moving prime` in `RHClose/`,
`RiemannHypothesis/`, `ClassicalRH/`, `PrimeNumberTheoremAnd/`, Mathlib, and
the vendored Sphere-Packing-Lean corpus found no existing moving-block theorem.
-/

namespace RHClose.PolyaPrimeBlocks

open Filter Set
open scoped ArithmeticFunction BigOperators Topology
open RHClose.PolyaPrimeNumberTheorem

/-- Von Mangoldt mass in `(floor (a exp w), floor (b exp w)]`. -/
noncomputable def primeBlockMass (a b w : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊a * Real.exp w⌋₊ ⌊b * Real.exp w⌋₊,
    (ArithmeticFunction.vonMangoldt n : ℝ)

/-- The moving block mass on its natural `exp w` scale. -/
noncomputable def normalizedPrimeBlockMass (a b w : ℝ) : ℝ :=
  primeBlockMass a b w / Real.exp w

/-- Every moving block has nonnegative von Mangoldt mass. -/
theorem primeBlockMass_nonneg (a b w : ℝ) : 0 ≤ primeBlockMass a b w := by
  unfold primeBlockMass
  exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

/-- The block is exactly the difference of its two Chebyshev-psi endpoints. -/
theorem primeBlockMass_eq_psi_sub {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    primeBlockMass a b w =
      Chebyshev.psi (b * Real.exp w) - Chebyshev.psi (a * Real.exp w) := by
  let A : ℕ := ⌊a * Real.exp w⌋₊
  let B : ℕ := ⌊b * Real.exp w⌋₊
  have hAB : A ≤ B := by
    exact Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right hab (Real.exp_pos w).le)
  have hdisjoint : Disjoint (Finset.Icc 0 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro n hncc hnoc
    exact (not_lt_of_ge (Finset.mem_Icc.mp hncc).2) (Finset.mem_Ioc.mp hnoc).1
  have hunion : Finset.Icc 0 A ∪ Finset.Ioc A B = Finset.Icc 0 B := by
    ext n
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hadd :
      (∑ n ∈ Finset.Icc 0 A, (ArithmeticFunction.vonMangoldt n : ℝ)) +
          (∑ n ∈ Finset.Ioc A B, (ArithmeticFunction.vonMangoldt n : ℝ)) =
        ∑ n ∈ Finset.Icc 0 B, (ArithmeticFunction.vonMangoldt n : ℝ) := by
    rw [← Finset.sum_union hdisjoint, hunion]
  unfold primeBlockMass
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  change (∑ n ∈ Finset.Ioc A B, (ArithmeticFunction.vonMangoldt n : ℝ)) =
    (∑ n ∈ Finset.Icc 0 B, (ArithmeticFunction.vonMangoldt n : ℝ)) -
      ∑ n ∈ Finset.Icc 0 A, (ArithmeticFunction.vonMangoldt n : ℝ)
  linarith

private theorem psi_mul_exp_ratio_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun w : ℝ => Chebyshev.psi (c * Real.exp w) / Real.exp w)
      atTop (nhds c) := by
  have hcarg : Tendsto (fun w : ℝ => c * Real.exp w) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hc
  have h := (psi_div_self_tendsto_one.comp hcarg).const_mul c
  convert h using 1
  · funext w
    simp only [Function.comp_apply]
    field_simp [hc.ne', Real.exp_ne_zero]
  · simp

/-- Weak PNT on a moving multiplicative interval. -/
theorem normalizedPrimeBlockMass_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (normalizedPrimeBlockMass a b) atTop (nhds (b - a)) := by
  have hrepr : normalizedPrimeBlockMass a b = fun w : ℝ =>
      Chebyshev.psi (b * Real.exp w) / Real.exp w -
        Chebyshev.psi (a * Real.exp w) / Real.exp w := by
    funext w
    rw [normalizedPrimeBlockMass, primeBlockMass_eq_psi_sub hab.le, sub_div]
  rw [hrepr]
  exact (psi_mul_exp_ratio_tendsto b (lt_trans ha hab)).sub
    (psi_mul_exp_ratio_tendsto a ha)

/-- Every fixed positive-width multiplicative block eventually carries at
least half its PNT main term. -/
theorem primeBlockMass_eventually_lower {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ w : ℝ in atTop,
      (b - a) / 2 * Real.exp w ≤ primeBlockMass a b w := by
  have ht := normalizedPrimeBlockMass_tendsto ha hab
  have hevent : ∀ᶠ w : ℝ in atTop,
      (b - a) / 2 < normalizedPrimeBlockMass a b w :=
    ht.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hevent] with w hw
  rw [normalizedPrimeBlockMass] at hw
  exact ((lt_div_iff₀ (Real.exp_pos w)).mp hw).le

#print axioms primeBlockMass
#print axioms normalizedPrimeBlockMass
#print axioms primeBlockMass_nonneg
#print axioms primeBlockMass_eq_psi_sub
#print axioms normalizedPrimeBlockMass_tendsto
#print axioms primeBlockMass_eventually_lower

end RHClose.PolyaPrimeBlocks
