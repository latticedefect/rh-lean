import Mathlib

open Complex Finset

namespace Generations

/-!
# The half-dimension (2026-10-29 (48))

Owner: "the half-dimension is extremely important. It's almost as if cause and effect cease to exist."

**Cause–effect pairs and the arrow.**
* `self_mirror_iff`: `ρ = 1 − ρ̄ ⇔ Re ρ = ½`. Off the line a zero and its mirror image `1 − ρ̄` are two distinct points
  (a cause–effect pair); on the half-dimension every point is its own mirror image.
* `mirror_arrow`: `|p^{−s}| = p^{1−2σ}·|p^{−(1−s)}|`. Off the line each prime's two mirror partners differ in size by
  `p^{1−2σ}`, an arrow pointing one way in scale; only at `σ = ½` is every prime balanced at once.
* **`finEuler_mirror_on_line`**: on `Re s = ½`, EVERY finite Euler product satisfies `Z_S(1 − s) = conj Z_S(s)`. The mirror
  is blind on the half-dimension to any finite set of primes: it cannot constrain the desert from the line.

**The half-dimension is the gate's own threshold (Rankin).**
* `rankin_bound`: `#{n ≤ N : n is X-smooth} ≤ N^σ·∏_{p<X} (1 − p^{−σ})⁻¹` for every `σ > 0`.
* `rankinExp_hasDerivAt`: the Rankin exponent `L(σ) = σ log N − Σ_{p∈S} log(1 − p^{−σ})` has derivative
  `log N − W_σ(S)`, with `W_σ(S) = Σ_{p∈S} log p/(p^σ − 1)`. `rankinW_antitone`: `W_σ` decreases in `σ`. So Rankin's
  optimal exponent (the dimension of the smooth integers below `N`) is `≤ ½` iff `W_½ ≤ log N`.
* `half_log_eq_log_cut`: the gate's budget `½ log(t/2π)` is `log N` for the Riemann–Siegel cut `N = √(t/2π)`.
* `fullW_le_rankinW`, **`qal_rankin_range`**: if the X-smooth integers below the cut are at most half-dimensional in
  Rankin's sense (`W_½(X) ≤ log N`), the gate's prime part is within budget at every height. The trivial range of the
  gate is the half-dimensional regime of the desert-smooth integers below the cut.
-/

theorem self_mirror_iff (ρ : ℂ) : ρ = 1 - (starRingEnd ℂ) ρ ↔ ρ.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at this
    linarith
  · intro h
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]; ring

theorem mirror_arrow {p : ℝ} (hp : 0 < p) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = p ^ (1 - 2 * s.re) * ‖(p : ℂ) ^ (-(1 - s))‖ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.norm_cpow_eq_rpow_re_of_pos hp, ← Real.rpow_add hp]
  congr 1
  simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
  ring

/-- A finite Euler product `Z_S(s) = ∏_{p ∈ S} (1 − p^{−s})⁻¹`. -/
noncomputable def finEuler (S : Finset ℕ) (s : ℂ) : ℂ := ∏ p ∈ S, (1 - (((p : ℝ)) : ℂ) ^ (-s))⁻¹

/-- **The mirror is blind on the half-dimension:** every finite Euler product is mirror-symmetric on the line. -/
theorem finEuler_mirror_on_line (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (t : ℝ) :
    finEuler S (1 - ((1 / 2 : ℂ) + t * I)) = (starRingEnd ℂ) (finEuler S ((1 / 2 : ℂ) + t * I)) := by
  unfold finEuler
  rw [map_prod]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hS p hp
  have he : -(1 - ((1 / 2 : ℂ) + t * I)) = (starRingEnd ℂ) (-((1 / 2 : ℂ) + t * I)) := by
    simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  rw [map_inv₀, map_sub, map_one, conj_cpow_ofReal hp0, he]

/-- `n ↦ n^{−σ}` as a multiplicative map. -/
noncomputable def rpowNegHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by push_cast; exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)

/-- **Rankin's bound:** `#{n ≤ N : n X-smooth} ≤ N^σ·∏_{p<X} (1 − p^{−σ})⁻¹`. -/
theorem rankin_bound (N X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ((Nat.smoothNumbersUpTo N X).card : ℝ) ≤
      (N : ℝ) ^ σ * ∏ p ∈ X.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  have hlt : ∀ {p : ℕ}, p.Prime → ‖rpowNegHom σ p‖ < 1 := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    show ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
  obtain ⟨_, hhas⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hlt X
  have heq : ∑' m : X.smoothNumbers, ((m : ℕ) : ℝ) ^ (-σ) =
      ∏ p ∈ X.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := hhas.tsum_eq
  have hsum : Summable (fun m : X.smoothNumbers => ((m : ℕ) : ℝ) ^ (-σ)) := hhas.summable
  have hind : Summable (X.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-σ))) :=
    (summable_subtype_iff_indicator).mp hsum
  have hle : ∑ n ∈ Nat.smoothNumbersUpTo N X, X.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-σ)) n ≤
      ∑' n, X.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-σ)) n :=
    hind.sum_le_tsum _ (fun i _ => Set.indicator_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) i)
  rw [← _root_.tsum_subtype] at hle
  have hterm : ∀ n ∈ Nat.smoothNumbersUpTo N X, (1 : ℝ) ≤ (N : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    intro n hn
    rw [Nat.mem_smoothNumbersUpTo] at hn
    have hn0 : n ≠ 0 := (Nat.mem_smoothNumbers.mp hn.2).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn.1
    rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hnpos σ)]
    exact Real.rpow_le_rpow hnpos.le hnN hσ.le
  calc ((Nat.smoothNumbersUpTo N X).card : ℝ) = ∑ n ∈ Nat.smoothNumbersUpTo N X, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Nat.smoothNumbersUpTo N X, (N : ℝ) ^ σ * (n : ℝ) ^ (-σ) := sum_le_sum hterm
    _ = (N : ℝ) ^ σ * ∑ n ∈ Nat.smoothNumbersUpTo N X,
          X.smoothNumbers.indicator (fun n : ℕ => (n : ℝ) ^ (-σ)) n := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        rw [Set.indicator_of_mem (Nat.mem_smoothNumbersUpTo.mp hn).2]
    _ ≤ (N : ℝ) ^ σ * ∑' m : X.smoothNumbers, ((m : ℕ) : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
    _ = (N : ℝ) ^ σ * ∏ p ∈ X.primesBelow, (1 - (p : ℝ) ^ (-σ))⁻¹ := by rw [heq]

/-- The Rankin exponent `L(σ) = σ log N − Σ_{p∈S} log(1 − p^{−σ})` (the log of Rankin's bound). -/
noncomputable def rankinExp (N : ℝ) (S : Finset ℕ) (σ : ℝ) : ℝ :=
  σ * Real.log N - ∑ p ∈ S, Real.log (1 - (p : ℝ) ^ (-σ))

/-- Rankin's weight `W_σ(S) = Σ_{p∈S} log p/(p^σ − 1)`. -/
noncomputable def rankinW (S : Finset ℕ) (σ : ℝ) : ℝ := ∑ p ∈ S, Real.log p / ((p : ℝ) ^ σ - 1)

lemma log_one_sub_rpow_neg_hasDerivAt {p : ℝ} (hp : 1 < p) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun x => Real.log (1 - p ^ (-x))) (Real.log p / (p ^ σ - 1)) σ := by
  have hp0 : 0 < p := by linarith
  have h1 : HasDerivAt (fun x => p ^ (-x)) (p ^ (-σ) * Real.log p * (-1)) σ :=
    ((Real.hasStrictDerivAt_const_rpow hp0 (-σ)).hasDerivAt).comp σ (hasDerivAt_neg σ)
  have hlt : p ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have h2 := (h1.const_sub 1).log (by linarith)
  have hps : 1 < p ^ σ := Real.one_lt_rpow hp hσ
  have hpos : 0 < p ^ σ := by linarith
  convert h2 using 1
  rw [Real.rpow_neg hp0.le]
  field_simp

theorem rankinExp_hasDerivAt (N : ℝ) {S : Finset ℕ} (hS : ∀ p ∈ S, 1 < p) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (rankinExp N S) (Real.log N - rankinW S σ) σ := by
  have hsum : HasDerivAt (fun x => ∑ p ∈ S, Real.log (1 - (p : ℝ) ^ (-x))) (rankinW S σ) σ := by
    unfold rankinW
    exact HasDerivAt.fun_sum fun p hp =>
      log_one_sub_rpow_neg_hasDerivAt (by exact_mod_cast hS p hp) hσ
  have hlin : HasDerivAt (fun x => x * Real.log N) (Real.log N) σ := by
    simpa using (hasDerivAt_id σ).mul_const (Real.log N)
  exact hlin.sub hsum

theorem rankinW_antitone {S : Finset ℕ} (hS : ∀ p ∈ S, 1 < p) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    rankinW S τ ≤ rankinW S σ := by
  unfold rankinW
  refine sum_le_sum fun p hp => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hS p hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  have h1 : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 hσ
  have h2 : (p : ℝ) ^ σ ≤ (p : ℝ) ^ τ := Real.rpow_le_rpow_of_exponent_le hp1.le hστ
  exact div_le_div_of_nonneg_left hlog (by linarith) (by linarith)

/-- The gate's budget is the log of the Riemann–Siegel cut. -/
theorem half_log_eq_log_cut {t : ℝ} (ht : 0 < t) :
    Real.log (t / (2 * Real.pi)) / 2 = Real.log (Real.sqrt (t / (2 * Real.pi))) := by
  rw [Real.log_sqrt (div_nonneg ht.le (by positivity))]

theorem fullW_le_rankinW (N : ℕ) : fullW N ≤ rankinW (primesUpTo N) (1 / 2) := by
  unfold fullW rankinW gw
  refine sum_le_sum fun p hp => ?_
  have hpp : p.Prime := (mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1.le
  rw [← Real.sqrt_eq_rpow]
  have hs : 1 < Real.sqrt (p : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hp1
  exact div_le_div_of_nonneg_left hlog (by linarith) (by linarith)

/-- **The half-dimensional regime is the gate's trivial range.** If `W_½(X) ≤ B` (with `B = log` of the
Riemann–Siegel cut, Rankin's half-dimensional condition), the prime clocks up to `X` never lean past `B`. -/
theorem qal_rankin_range (N : ℕ) (t B : ℝ) (hB : rankinW (primesUpTo N) (1 / 2) ≤ B) :
    magnet N t ≤ B := by
  have hw : ∀ p ∈ primesUpTo N, 0 ≤ gw p := fun p _ => by
    unfold gw; exact div_nonneg (Real.log_natCast_nonneg p) (Real.sqrt_nonneg _)
  have : magnet N t ≤ fullW N := by
    unfold magnet fullW
    apply sum_le_sum; intro p hp
    nlinarith [hw p hp, Real.cos_le_one (t * Real.log p)]
  linarith [fullW_le_rankinW N]

end Generations
