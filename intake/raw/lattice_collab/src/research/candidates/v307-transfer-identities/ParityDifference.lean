import TransferTail

/-!
V307 ParityDifference (source candidate; structural identities only).

No estimate is claimed and no RH node moves. Over the pinned V295 declarations
`h = μ * r` (`r n = 1/n²`), `P = (μ ⬝ r) * ζ`, `muAF = (μ : ArithmeticFunction ℝ)` and
the pinned product formulas `h_eq_square_sum`, `square_sum_eq_product`,
`P_eq_prime_product`, this file records the pointwise relations of
`CODEX_RESULT_P5C.md` (b):

* `eta n = μ(rad n) (rad n / n)²` with Mathlib's `UniqueFactorizationMonoid.radical`
  (guardrail G1: `radical 0 = 1`, so every statement assumes `n ≠ 0`);
* `h_eq_eta_mul_P`: `h n = eta n * P n`;
* `parityDeficit := P - h` (an `ArithmeticFunction ℝ`, guardrail G2),
  `parityDeficit n = (1 - eta n) * P n` and `0 ≤ parityDeficit n ≤ 2 * P n`.
-/

noncomputable section
open Finset ArithmeticFunction

namespace DesertTargetAudit.V307

/-- Radical-parity factor `eta n = μ(rad n) (rad n / n)²`. -/
def eta (n : ℕ) : ℝ :=
  V295.muAF (UniqueFactorizationMonoid.radical n) *
    (((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) / n) ^ 2

/-- The parity deficit `F = P - h` as an arithmetic function. -/
def parityDeficit : ArithmeticFunction ℝ := V295.P - V295.h

theorem parityDeficit_apply (n : ℕ) : parityDeficit n = V295.P n - V295.h n :=
  af_sub_apply _ _ _

/-- Mathlib's radical of a natural number is the product of its prime factors
(guardrail G3: `UniqueFactorizationMonoid.primeFactors = Nat.primeFactors`). -/
theorem radical_eq_prod (n : ℕ) :
    UniqueFactorizationMonoid.radical n = ∏ p ∈ n.primeFactors, p := by
  rw [UniqueFactorizationMonoid.radical, UniqueFactorizationMonoid.primeFactors_eq_natPrimeFactors]
  rfl

theorem muAF_mult : ArithmeticFunction.IsMultiplicative V295.muAF := by
  unfold V295.muAF
  exact ArithmeticFunction.isMultiplicative_moebius.intCast

theorem muAF_prime {p : ℕ} (hp : p.Prime) : V295.muAF p = -1 := by
  simp [V295.muAF, ArithmeticFunction.moebius_apply_prime hp]

theorem muAF_radical (n : ℕ) :
    V295.muAF (UniqueFactorizationMonoid.radical n) = ∏ _ ∈ n.primeFactors, (-1 : ℝ) := by
  rw [radical_eq_prod, muAF_mult.map_prod_of_subset_primeFactors n _ (Finset.Subset.refl _)]
  exact Finset.prod_congr rfl (fun p hp => muAF_prime (Nat.prime_of_mem_primeFactors hp))

theorem prod_factor_identity (n : ℕ) :
    (∏ _ ∈ n.primeFactors, (-1 : ℝ)) * (∏ p ∈ n.primeFactors, (p : ℝ)) ^ 2 *
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ 2) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp
  ring

/-- `h n = eta n * P n` for every `n ≠ 0` (prime by prime from the pinned products). -/
theorem h_eq_eta_mul_P {n : ℕ} (hn : n ≠ 0) : V295.h n = eta n * V295.P n := by
  rw [V295.h_eq_square_sum hn, V295.square_sum_eq_product hn, V295.P_eq_prime_product hn, eta,
    muAF_radical, radical_eq_prod, Nat.cast_prod, V295.r_apply, ← prod_factor_identity, div_pow]
  ring

/-- `|eta n| ≤ 1` for `n ≠ 0` (uses `rad n ≤ n`, which needs `n ≠ 0`). -/
theorem eta_abs_le_one {n : ℕ} (hn : n ≠ 0) : |eta n| ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hrad : ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ n := by
    exact_mod_cast Nat.radical_le_self_iff.mpr hn
  have hq0 : 0 ≤ ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) / n :=
    div_nonneg (Nat.cast_nonneg _) hn0.le
  have hq1 : ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hrad
  rw [eta, abs_mul,
    abs_of_nonneg (sq_nonneg (((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) / n))]
  exact mul_le_one₀ (V295.muAF_abs_le_one _) (sq_nonneg _) (pow_le_one₀ hq0 hq1)

/-- `parityDeficit n = (1 - eta n) * P n` for `n ≠ 0`. -/
theorem parityDeficit_eq {n : ℕ} (hn : n ≠ 0) : parityDeficit n = (1 - eta n) * V295.P n := by
  rw [parityDeficit_apply, h_eq_eta_mul_P hn]
  ring

/-- `0 ≤ parityDeficit n ≤ 2 * P n` for `n ≠ 0`. Pointwise only; this signs no reader. -/
theorem parityDeficit_bounds {n : ℕ} (hn : n ≠ 0) :
    0 ≤ parityDeficit n ∧ parityDeficit n ≤ 2 * V295.P n := by
  rw [parityDeficit_eq hn]
  have hP := P_pos hn
  have hη := abs_le.mp (eta_abs_le_one hn)
  constructor
  · exact mul_nonneg (by linarith [hη.2]) hP.le
  · nlinarith [hη.1, hP]

end DesertTargetAudit.V307
