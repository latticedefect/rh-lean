import DeterminantTransfer

/-! Independent typed surface from original specification 830e2141 endpoints P/F.
Definitions are explicitly reduced to the original blocks, kernel and restrictions.
This harness checks types; it adds no mathematical proof to the candidate. -/
open Finset
namespace V291PFReview
open DesertTargetAudit

noncomputable def expectedBlock (x w : ℝ) : Finset ℕ :=
  Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊
noncomputable def expectedWindow (x : ℝ) : ℕ := ⌈4 * x⌉₊ - 1
noncomputable def expectedKernel (x w : ℝ) (a : ℕ) : ℝ :=
  ((∑ n ∈ expectedBlock x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) -
    Real.sqrt a * (∑ n ∈ expectedBlock x w, (1 : ℝ) / n)) / a
noncomputable def expectedPrime (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (V282.blk x w).filter Nat.Prime, V282.kW x w p * g p
noncomputable def expectedComposite (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ (V282.blk x w).filter (fun n => ¬ Nat.Prime n), V282.kW x w n * g n
noncomputable def expectedDelta (x w : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ n ∈ expectedBlock x w, expectedKernel x w n * g n
noncomputable def expectedDeterminant (x w : ℝ) : ℝ :=
  (∑ n ∈ expectedBlock x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) *
      (∑ n ∈ expectedBlock x w, (ArithmeticFunction.vonMangoldt n - 1) / n) -
    (∑ n ∈ expectedBlock x w, (1 : ℝ) / n) *
      (∑ n ∈ expectedBlock x w, (ArithmeticFunction.vonMangoldt n - 1) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)))

theorem block_definition : V282.blk = expectedBlock := rfl
theorem block_supplier_identity : V287.blk = expectedBlock := rfl
theorem window_definition : V291.windowN = expectedWindow := rfl
theorem kernel_definition : V282.kW = expectedKernel := rfl
theorem prime_definition : V291.primeObjective = expectedPrime := rfl
theorem composite_definition : V291.compositeObjective = expectedComposite := rfl
theorem delta_definition : V282.deltaW = expectedDelta := rfl
theorem determinant_definition : V282.detBlk = expectedDeterminant := rfl

theorem kernel_envelope {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ expectedBlock x w) :
    |expectedKernel x w n| ≤ 7 / Real.sqrt x := V291.kW_abs_le hx hw hn

theorem upper_prime_pinning {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
    (hW : ∀ m, (expectedWindow x + 1) / 2 ≤ m → m ≤ expectedWindow x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    {p : ℕ} (hp : p ∈ expectedBlock (2*x) 2) (hpP : Nat.Prime p) :
    g p = Real.log p := V291.upper_prime_pinned hx g hg0 hgB hW hp hpP

theorem prime_distance {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
    (hW : ∀ m, (expectedWindow x + 1) / 2 ≤ m → m ≤ expectedWindow x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2*x) 2 ≤ V288.localizationR (2*x) 2) :
    |expectedPrime x w g - expectedPrime x w ArithmeticFunction.vonMangoldt| ≤
      7168 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4*x))^2 + 3 * Real.log (4*x)) / Real.sqrt x :=
  V291.primeObjective_distance hx hw g hg0 hgB hW hJB

theorem actual_mangoldt_feasible (x w : ℝ) (hx : 2 ≤ x) (hw : 1 < w) :
    V288.endpointMass ArithmeticFunction.vonMangoldt x w ≤ V288.localizationR x w :=
  V288.endpointMass_vonMangoldt_le x w hx hw

theorem complete_partition (x w : ℝ) (g : ℕ → ℝ) :
    expectedDelta x w g = expectedPrime x w g + expectedComposite x w g :=
  V291.deltaW_eq_prime_add_composite x w g

theorem composite_distance {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hJU : V288.endpointMass g x 4 ≤ V288.localizationR x 4) :
    |expectedComposite x w g - expectedComposite x w ArithmeticFunction.vonMangoldt| ≤
      14336 * (3 * (Real.log (4*x))^2 + 7 * Real.log (4*x)) :=
  V291.compositeObjective_distance hx hw g hg0 hJU

theorem full_determinant_distance {x w : ℝ} (hx : 128 ≤ x) (hw : w = 2 ∨ w = 4)
    (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
    (hW : ∀ m, (expectedWindow x + 1) / 2 ≤ m → m ≤ expectedWindow x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJB : V288.endpointMass g (2*x) 2 ≤ V288.localizationR (2*x) 2)
    (hJU : V288.endpointMass g x 4 ≤ V288.localizationR x 4) :
    |expectedDelta x w g - expectedDeterminant x w| ≤
      7168 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4*x))^2 + 3 * Real.log (4*x)) / Real.sqrt x +
      14336 * (3 * (Real.log (4*x))^2 + 7 * Real.log (4*x)) :=
  V291.full_determinant_distance hx hw g hg0 hgB hW hJB hJU

end V291PFReview
