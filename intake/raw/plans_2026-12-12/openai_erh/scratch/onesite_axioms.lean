import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# LevelZ's integer as a one-site tensor in OpenAI's price geometry

OpenAI's prices (`FlexPrice S v`, `Price/Defs.lean`, ported here unchanged) are log-prices of tensors laid out on sites, at a
non-archimedean absolute value `v`. Their scalar law is `val (c • T) = logBot (v c) + val T`. An integer `Z` is a one-site
tensor, the single entry `Z` on the format `Unit` (`oneSite`, `scalar`). So:

- `real_scalar`: at a place `v`, the price of `Z` is `log |Z|_v` plus the price of `1`.
- `price_drop`: at a prime `p` with `p^m ∣ Z`, the `p`-adic price drops by at least `m log p`. This is LevelZ's collapse (a),
  `p^{mult p} ∣ Z`, read as a price.
- `total_drop_le`: over any finite set of primes, the total drop is at most `log |Z|`. This is the product formula, the
  archimedean place paying for the others, and the size side (c) of LevelZ.
- `levelZ_price`: the two together, `Σ mult_p log p ≤ Σ drop_p ≤ log |Z|`. This is the integer comparison of LevelZ
  (`RH.StepanovM5.sum_mult_log_le_log_abs`, the record's proved form) as a statement about OpenAI's prices of a one-site
  tensor.

More sites are the step past the integer. OpenAI's `ArithmeticBound` and `GainLowerBound` compare the prices of tensors on
many sites of the plane, where the direct-sum law (`Price.direct`, a LogSumExp of width `Flat.width`) prices a sum near its
largest block instead of adding.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {S : Type}

/-- The one-site layout: the tensor format `Unit` (a single entry), the same at every site. -/
abbrev oneSite (S : Type) : Layout S Unit := Layout.subsingle S Unit

/-- The one-site tensor with entry `c`. -/
def scalar (c : ℚ) : Unit → ℚ := fun _ => c

/-- At any place `v`, the price of the one-site tensor `c` is `logBot (v c)` plus the price of `1` (their scalar law). -/
theorem price_scalar {v : AbsoluteValue ℚ ℝ} (P : FlexPrice S v) (c : ℚ) :
    P.val (oneSite S) (scalar c) = logBot (v c) + P.val (oneSite S) (scalar 1) := by
  have h : scalar c = c • scalar 1 := by funext u; simp [scalar]
  rw [h, P.val_smul]

/-- For `c ≠ 0`, the real price of the one-site tensor `c` is `log (v c)` plus the real price of `1`. -/
theorem real_scalar {v : AbsoluteValue ℚ ℝ} (P : FlexPrice S v) {c : ℚ} (hc : c ≠ 0) :
    P.real (oneSite S) (scalar c) = Real.log (v c) + P.real (oneSite S) (scalar 1) := by
  have hv : v c ≠ 0 := v.ne_zero_iff.mpr hc
  have h1 : P.val (oneSite S) (scalar 1) ≠ ⊥ := by
    rw [Ne, P.val_eq_bot]; intro h; have := congrFun h (); simp [scalar] at this
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp h1
  unfold FlexPrice.real
  rw [price_scalar, ← hr, logBot, if_neg hv]
  rfl

/-- At a prime `p`, the logarithm of the `p`-adic absolute value of a nonzero integer `Z` is `−v_p(Z) log p`. -/
theorem log_padic_int (p : ℕ) [Fact p.Prime] {Z : ℤ} (hZ : Z ≠ 0) :
    Real.log (Rat.AbsoluteValue.padic p (Z : ℚ)) = - ((padicValInt p Z : ℝ) * Real.log p) := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hZ),
    padicValRat.of_int]
  push_cast
  rw [Real.log_zpow]
  push_cast; ring

/-- At a prime `p` and `Z ≠ 0`, the `p`-adic real price of the one-site tensor `1` minus that of `Z` is `v_p(Z) log p`. -/
theorem drop_eq (p : ℕ) [Fact p.Prime] (P : FlexPrice S (Rat.AbsoluteValue.padic p)) {Z : ℤ} (hZ : Z ≠ 0) :
    P.real (oneSite S) (scalar 1) - P.real (oneSite S) (scalar Z) = (padicValInt p Z : ℝ) * Real.log p := by
  rw [real_scalar P (by exact_mod_cast hZ : (Z : ℚ) ≠ 0), log_padic_int p hZ]; ring

/-- **Collapse as a price.** At a prime `p` with `p^m ∣ Z ≠ 0`, the `p`-adic price of the one-site tensor `Z` is at least
`m log p` below the price of `1`. -/
theorem price_drop (p : ℕ) [Fact p.Prime] (P : FlexPrice S (Rat.AbsoluteValue.padic p)) {Z : ℤ} (hZ : Z ≠ 0) {m : ℕ}
    (hm : (p : ℤ) ^ m ∣ Z) :
    (m : ℝ) * Real.log p ≤ P.real (oneSite S) (scalar 1) - P.real (oneSite S) (scalar Z) := by
  rw [drop_eq p P hZ]
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hle : m ≤ padicValInt p Z := by
    rcases (padicValInt_dvd_iff m Z).mp hm with h | h
    · exact absurd h hZ
    · exact h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hp.le

/-- For an integer `Z` and any finite set `T` of primes, `Σ_{p∈T} v_p(Z) log p ≤ log |Z|`, with `v_p(Z)` the exponent of
`p` in `|Z|`. -/
theorem sum_factorization_log_le (Z : ℤ) (T : Finset Nat.Primes) :
    ∑ p ∈ T, (Z.natAbs.factorization p.1 : ℝ) * Real.log p.1 ≤ Real.log |(Z : ℝ)| := by
  set n := Z.natAbs
  have hlog : Real.log |(Z : ℝ)| = Real.log n := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hlog, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  let e : Nat.Primes ↪ ℕ := ⟨fun p => p.1, fun a b h => Subtype.ext h⟩
  have hnn : ∀ q : ℕ, 0 ≤ (n.factorization q : ℝ) * Real.log q :=
    fun q => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
  calc ∑ p ∈ T, (n.factorization p.1 : ℝ) * Real.log p.1
      = ∑ q ∈ T.map e, (n.factorization q : ℝ) * Real.log q :=
        (Finset.sum_map T e fun q => (n.factorization q : ℝ) * Real.log q).symm
    _ ≤ ∑ q ∈ T.map e ∪ n.factorization.support, (n.factorization q : ℝ) * Real.log q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun q _ _ => hnn q)
    _ = ∑ q ∈ n.factorization.support, (n.factorization q : ℝ) * Real.log q :=
        (Finset.sum_subset Finset.subset_union_right
          (fun q _ hq => by simp [Finsupp.notMem_support_iff.mp hq])).symm

/-- **The product formula as a price bound.** Over any finite set of primes, the total `p`-adic price drop of the one-site
tensor `Z ≠ 0` is at most `log |Z|`. -/
theorem total_drop_le {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes)
    (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)) :
    ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤ Real.log |(Z : ℝ)| := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p _ => ?_) (sum_factorization_log_le Z T)
  have : Fact p.1.Prime := ⟨p.2⟩
  rw [drop_eq p.1 (P p) hZ, Nat.factorization_def _ p.2]
  rfl

/-- **LevelZ's comparison in OpenAI's prices.** For `Z ≠ 0` with `p^{mult p} ∣ Z` for `p ∈ T`:
`Σ_{p∈T} mult_p log p ≤ Σ_{p∈T} (price drop at p) ≤ log |Z|`. On the proof path: the integer case (one site) of the
comparison OpenAI's tensor geometry runs on many sites; its outer inequality is the record's `sum_mult_log_le_log_abs`. -/
theorem levelZ_price {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes) (mult : Nat.Primes → ℕ)
    (hdiv : ∀ p ∈ T, (p.1 : ℤ) ^ mult p ∣ Z)
    (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)) :
    ∑ p ∈ T, (mult p : ℝ) * Real.log p.1 ≤
        ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ∧
      ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤ Real.log |(Z : ℝ)| := by
  refine ⟨Finset.sum_le_sum fun p hp => ?_, total_drop_le hZ T P⟩
  have : Fact p.1.Prime := ⟨p.2⟩
  exact price_drop p.1 (P p) hZ (hdiv p hp)

#print axioms price_scalar
#print axioms real_scalar
#print axioms price_drop
#print axioms total_drop_le
#print axioms levelZ_price
end RH.OpenAIERH.Tensor
