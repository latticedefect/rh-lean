import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
noncomputable section
namespace RH.OpenAIERH.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {S : Type}
abbrev oneSite (S : Type) : Layout S Unit := Layout.subsingle S Unit
def scalar (c : ℚ) : Unit → ℚ := fun _ => c

theorem price_scalar {v : AbsoluteValue ℚ ℝ} (P : FlexPrice S v) (c : ℚ) :
    P.val (oneSite S) (scalar c) = logBot (v c) + P.val (oneSite S) (scalar 1) := by
  have h : scalar c = c • scalar 1 := by funext u; simp [scalar]
  rw [h, P.val_smul]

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

/-- For `Z ≠ 0` and any finite set `T` of primes, `Σ_{p∈T} v_p(Z) log p ≤ log |Z|`, with `v_p(Z)` the exponent of `p` in
`|Z|`. -/
theorem sum_factorization_log_le {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes) :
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

theorem total_drop_le {Z : ℤ} (hZ : Z ≠ 0) (T : Finset Nat.Primes)
    (P : ∀ p : Nat.Primes, FlexPrice S (@Rat.AbsoluteValue.padic p.1 ⟨p.2⟩)) :
    ∑ p ∈ T, ((P p).real (oneSite S) (scalar 1) - (P p).real (oneSite S) (scalar Z)) ≤ Real.log |(Z : ℝ)| := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p _ => ?_) (sum_factorization_log_le hZ T)
  have : Fact p.1.Prime := ⟨p.2⟩
  rw [drop_eq p.1 (P p) hZ, Nat.factorization_def _ p.2]
  rfl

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
