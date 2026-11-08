import EndpointBounds

/-! Independent typed acceptance surface, transcribed from original 830e2141
and the explicit primeDeficit summand correction in INTENDED_CORE. -/

open Finset
namespace V291Review
open DesertTargetAudit

noncomputable def expectedCoeff (x w : ℝ) (n : ℕ) : ℝ :=
  if n ∈ V287.blk x w then
    ∑ m ∈ (V287.blk x w).filter (fun m => m ≠ n ∧ 1 < Nat.gcd m n),
      |Real.sqrt m - Real.sqrt n| / ((n : ℝ) * m)
  else 0
noncomputable def expectedWindow (x : ℝ) : ℕ := ⌈4 * x⌉₊ - 1
noncomputable def expectedPrimes (x : ℝ) : Finset ℕ :=
  (V287.blk x 2).filter Nat.Prime
noncomputable def expectedDeficit (x : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ p ∈ expectedPrimes x, (Real.log p - g p)

theorem coefficient_definition : V291.endpointCoeff = expectedCoeff := rfl
theorem window_definition : V291.windowN = expectedWindow := rfl
theorem primes_definition : V291.lowerPrimes = expectedPrimes := rfl
theorem deficit_definition : V291.primeDeficit = expectedDeficit := rfl

theorem coefficient_nonnegative (x w : ℝ) (n : ℕ) :
    0 ≤ expectedCoeff x w n := V291.endpointCoeff_nonneg x w n
theorem coefficient_support {x w : ℝ} {n : ℕ} (hn : n ∉ V287.blk x w) :
    expectedCoeff x w n = 0 := V291.endpointCoeff_eq_zero_of_not_mem hn
theorem mass_identity (g : ℕ → ℝ) (x w : ℝ) :
    V288.endpointMass g x w = ∑ n ∈ V287.blk x w, expectedCoeff x w n * g n :=
  V291.endpointMass_eq_sum_endpointCoeff g x w

theorem strong_minFac_bound {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ V287.blk x 2) (hnp : ¬ Nat.Prime n) :
    1 / (256 * Real.sqrt 2 * (n.minFac : ℝ) * Real.sqrt x) ≤ expectedCoeff x 2 n :=
  V291.endpointCoeff_composite_lower hx hn hnp
theorem width_two_bound {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ V287.blk x 2) (hnp : ¬ Nat.Prime n) :
    1 / (512 * x) ≤ expectedCoeff x 2 n :=
  V291.endpointCoeff_composite_uniform hx hn hnp
theorem width_four_bound {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ V287.blk x 4) (hnp : ¬ Nat.Prime n) :
    1 / (1024 * x) ≤ expectedCoeff x 4 n :=
  V291.endpointCoeff_composite_four hx hn hnp

theorem exact_row_endpoints {x : ℝ} (hx : 128 ≤ x) {n : ℕ}
    (hn : n ∈ V287.blk (2*x) 2) :
    (expectedWindow x + 1) / 2 ≤ n ∧ n ≤ expectedWindow x :=
  V291.upper_block_mem_row hx hn
theorem four_divisors {p : ℕ} (hp : Nat.Prime p) :
    Nat.divisors (2 * p) = {1, 2, p, 2 * p} := V291.divisors_two_mul_prime hp
theorem least_factor {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (2 * p).minFac = 2 := V291.minFac_twice_prime hp hp2

theorem joint_mass_bound {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
    (hW : ∀ m, (expectedWindow x + 1) / 2 ≤ m → m ≤ expectedWindow x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m) :
    expectedDeficit x g + ((expectedPrimes x).card : ℝ) * (Real.log 2 - g 2) ≤
      1024 * Real.sqrt x * V288.endpointMass g (2*x) 2 :=
  V291.joint_deficit_le_endpointMass hx g hg0 hgB hW

theorem joint_localization_bound {x : ℝ} (hx : 128 ≤ x) (g : ℕ → ℝ)
    (hg0 : ∀ n, 1 ≤ n → n ≤ expectedWindow x → 0 ≤ g n)
    (hgB : ∀ n, 1 ≤ n → n ≤ expectedWindow x → g n ≤ Real.log n)
    (hW : ∀ m, (expectedWindow x + 1) / 2 ≤ m → m ≤ expectedWindow x →
      ∑ d ∈ Nat.divisors m, g d = Real.log m)
    (hJ : V288.endpointMass g (2*x) 2 ≤ V288.localizationR (2*x) 2) :
    expectedDeficit x g + ((expectedPrimes x).card : ℝ) * (Real.log 2 - g 2) ≤
      1024 * (1 - 1 / Real.sqrt 2) *
        ((Real.log (4*x))^2 + 3 * Real.log (4*x)) :=
  V291.joint_deficit_le_localization hx g hg0 hgB hW hJ

end V291Review
