-- VENDORED from intake/raw/plans_2026-11-20/stepanov_m5/StepanovM5.lean@643a10f99 (whole file, sealed as it is; source sha256 72ab24bf2f1679a1790a208338edb584e8d3e046ef9f95e89a5ca0d603bff414): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# StepanovM5 — the characteristic-0 Stepanov count on windows (M5 of `plans_2026-11-03/stitches/STITCHES.md`)

Stepanov over `𝔽_q` (`RHClose/Curves/RiemannHypothesisHEC.lean`, `hasse_vanishing_card_bound`): a nonzero auxiliary
polynomial vanishing to order `ℓ` at every point of `S` bounds the count, `|S| ℓ ≤ deg`. Over `ℤ` the vanishing is
divisibility and the degree is the archimedean size: a nonzero integer divisible by `p^{ℓ_p}` for `p ∈ S` has
`Σ ℓ_p log p ≤ log |N|` (`sum_mult_log_le_log_abs`, the product formula). Weil positivity is a bound of that kind,
`2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n) ≤ 2M₀² + (1/π) ∫ ĝ² k`, so an auxiliary integer whose divisibility dominates the window's
prime side and whose size fits its archimedean side forces `weilForm x g ≥ 0` (`weilForm_nonneg_of_auxiliary`), and such
auxiliaries on every pole-free window give RH and `widen_core_ge_three`.

`nonempty_auxiliary_of_margin`: a window with room `log 2` beyond the prime side has an auxiliary (`N = 2^m`). So the door's
strength is in the construction of `N`, as in Stepanov: divisibility that holds by structure and a size bounded by
construction, not chosen after the fact.
-/

namespace RH.StepanovM5

open RH.Thesis

/-- For distinct primes, the prime powers dividing an integer have their product dividing it. On the proof path it is the
divisibility half of the product formula. -/
theorem prod_prime_pow_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (ℓ : ℕ → ℕ) {N : ℤ}
    (h : ∀ p ∈ S, ((p ^ ℓ p : ℕ) : ℤ) ∣ N) : ((∏ p ∈ S, p ^ ℓ p : ℕ) : ℤ) ∣ N := by
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro p hp q hq hpq
  exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq))

/-- **The characteristic-0 Stepanov count.** A nonzero integer divisible by `p^{ℓ_p}` for each prime `p ∈ S` has
`Σ_{p∈S} ℓ_p log p ≤ log |N|`. On the proof path it is the counting step of Stepanov's method over `ℤ`, in place of the
Hasse-derivative count over `𝔽_q`. -/
theorem sum_mult_log_le_log_abs {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (ℓ : ℕ → ℕ) {N : ℤ} (hN : N ≠ 0)
    (h : ∀ p ∈ S, ((p ^ ℓ p : ℕ) : ℤ) ∣ N) :
    ∑ p ∈ S, (ℓ p : ℝ) * Real.log p ≤ Real.log |(N : ℝ)| := by
  have hd := prod_prime_pow_dvd hS ℓ h
  have hpos : 0 < ∏ p ∈ S, p ^ ℓ p := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hle : ∏ p ∈ S, p ^ ℓ p ≤ N.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hN) (Int.natCast_dvd.1 hd)
  have hle' : ((∏ p ∈ S, p ^ ℓ p : ℕ) : ℝ) ≤ |(N : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hle
  have hlog := Real.log_le_log (by exact_mod_cast hpos) hle'
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by have := (hS p hp).pos; positivity)] at hlog
  refine le_of_eq_of_le (Finset.sum_congr rfl fun p _ => ?_) hlog
  rw [Nat.cast_pow, Real.log_pow]

/-- An auxiliary for the window `g` at level `x`: a nonzero integer `N` divisible by `p^{mult p}` for the primes `p ∈ S`, the
divisibility dominating twice the prime comb, and `log |N|` at most the archimedean side `2M₀² + (1/π)∫ĝ²k`. On the proof
path it is the input of the characteristic-0 Stepanov door (M5): the object a construction (CM theory over `ℤ`) supplies. -/
structure Auxiliary (x : ℝ) (g : ℝ → ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  N : ℤ
  ne_zero : N ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ N
  count : 2 * primeComb x g ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(N : ℝ)| ≤ 2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)

/-- **Door (M5): an auxiliary forces Weil positivity.** On the proof path it turns an auxiliary at `(x, g)` into
`0 ≤ weilForm x g`, through the characteristic-0 Stepanov count. -/
theorem weilForm_nonneg_of_auxiliary {x : ℝ} {g : ℝ → ℝ} (A : Auxiliary x g) : 0 ≤ weilForm x g := by
  have h := sum_mult_log_le_log_abs A.prime A.mult A.ne_zero A.dvd
  have h1 := A.count; have h2 := A.size
  unfold weilForm; linarith

/-- **Door: auxiliaries on every pole-free window of every level give the Riemann hypothesis.** On the proof path it is
photon-free positivity (`leaf_iff_photonFree`) from M5. -/
theorem riemannHypothesis_of_auxiliaries
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → Nonempty (Auxiliary x g)) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (RH.Hub.leaf_iff_photonFree.2
    fun x hx g hg hm => (h x hx g hg hm).elim fun A => weilForm_nonneg_of_auxiliary A)

/-- **Door: auxiliaries at level `n + 1` give the live path's open statement at `n`.** On the proof path it is
`widen_core_ge_three` at `n` from M5 on the pole-free windows of level `n + 1` (`widen_core_iff`). -/
theorem widen_core_ge_three_of_auxiliaries (n : ℕ) (hn : 3 ≤ n) (_ : RH.Thesis.Transfer.PFLevel (n : ℝ))
    (h : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → Nonempty (Auxiliary ((n : ℝ) + 1) g)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (RH.Stitch.TransferStep.widen_core_iff (by omega)).2
    fun g hg hm => (h g hg hm).elim fun A => weilForm_nonneg_of_auxiliary A

/-- A window with room `log 2` beyond its prime side has an auxiliary, `N = 2^m` with `m = ⌈max(2·comb, 0)/log 2⌉`. On the
proof path it says the M5 door is as strong as the construction of `N`: an auxiliary chosen after the fact is Weil positivity
with a margin. -/
theorem nonempty_auxiliary_of_margin {x : ℝ} {g : ℝ → ℝ}
    (h : Real.log 2 + max (2 * primeComb x g) 0 ≤ 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)) :
    Nonempty (Auxiliary x g) := by
  set c := max (2 * primeComb x g) 0 with hc
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ c := le_max_right _ _
  set m := ⌈c / Real.log 2⌉₊ with hm
  have hm1 : c ≤ m * Real.log 2 := by
    have := Nat.le_ceil (c / Real.log 2); rw [div_le_iff₀ hl] at this; exact this
  have hm2 : (m : ℝ) * Real.log 2 ≤ c + Real.log 2 := by
    have := Nat.ceil_lt_add_one (div_nonneg hc0 hl.le)
    have h' : (m : ℝ) < c / Real.log 2 + 1 := this
    have := (mul_lt_mul_of_pos_right h' hl).le
    rw [add_mul, div_mul_cancel₀ _ hl.ne', one_mul] at this; exact this
  refine ⟨⟨{2}, by simp [Nat.prime_two], fun _ => m, 2 ^ m, by positivity, by simp, ?_, ?_⟩⟩
  · simp only [Finset.sum_singleton, Nat.cast_ofNat]
    exact (le_max_left _ _).trans hm1
  · rw [show |((2 ^ m : ℤ) : ℝ)| = (2 : ℝ) ^ m by push_cast; exact abs_of_pos (by positivity), Real.log_pow]
    linarith

end RH.StepanovM5
