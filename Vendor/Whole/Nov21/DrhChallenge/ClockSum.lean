-- MOVED from intake/raw/plans_2026-11-21/drh_challenge/ClockSum.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.DrhChallenge.DRHDoors

/-!
# ClockSum: deep RH read on the line is the coins times the clocks adding up, and one point of the line is enough

Tom, 2026-11-21: "yes.. but we should be past the restatment you just have the deep RH there if you look".

On the critical line the Euler factor of `χ` at a prime `p` is `1 − z_p`, `z_p = χ(p) p^{−(½+it)} = χ(p) · p^{−it} / √p`: the
letter's coin `χ(p)`, the mode's clock `p^{−it}` (`RH.ModeClock`), the Kerr horizon `√p` (`RH.KerrFactor`). The partial Euler
product is `exp` of `Σ_p −log(1 − z_p) = Σ_p (z_p + z_p²/2) + Σ_p r_p`, and the remainders are cubic: `‖r_p‖ ≤ 2 p^{−3/2}`
(`norm_rem_le`), so `Σ_p r_p` converges absolutely (`summable_rem`).

* `clockSum χ t x = Σ_{p ≤ x} (z_p + z_p²/2)`: the coins times the clocks, to second order.
* `tendsto_prod_of_clockSum`: if the clock sum converges at one height `t`, the partial Euler products at `½ + it` converge to
  `exp(C + Σ r) ≠ 0`.
* `lFunction_ne_zero_of_clockSum`: through the record's Conrad step (`RH.DRHDoors.primeSeriesRight_of_ne_zero_limit`) and
  `lFunction_ne_zero_of_primeSeriesRight`, a clock sum converging at one point of the line gives `L(s, χ) ≠ 0` on `Re s > ½`.
* `clockSum_of_deepRHChar`: the challenge's deep RH gives, for every non-principal `χ`, a point of the line where the clock
  sum converges. So `ClockSumsAtOnePoint` is implied by `DeepRHChar`, and
* `everyCharacter_of_clockSums`: with the `ζ` form, the clock sums at one point per character give the GRH root's statement:
  the character half of `RH.DRHDoors.everyCharacter_of_deepRH` from one point of the line instead of the whole line.
-/

set_option autoImplicit false
noncomputable section

namespace RH.ClockSum

open Complex Filter Topology

/-- The Euler-factor term at `½ + it`: the coin `χ(n)` times the clock `n^{−it}` over the horizon `√n`. -/
def zc {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod N) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))

/-- The clock sum to second order: `Σ_{p ≤ x} (z_p + z_p²/2)`. -/
def clockSum {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (x : ℕ) : ℂ :=
  ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (zc χ t p + zc χ t p ^ 2 / 2)

/-- The cubic remainder `−log(1 − z_p) − (z_p + z_p²/2)` at a prime, `0` off the primes. -/
def rem {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then -Complex.log (1 - zc χ t n) - (zc χ t n + zc χ t n ^ 2 / 2) else 0

/-- `‖−log(1 − z) − (z + z²/2)‖ ≤ 2‖z‖³` for `‖z‖ ≤ ¾`. -/
lemma norm_neg_log_sub_le {z : ℂ} (hz : ‖z‖ ≤ 3 / 4) :
    ‖-Complex.log (1 - z) - (z + z ^ 2 / 2)‖ ≤ 2 * ‖z‖ ^ 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  have ht : Complex.logTaylor (2 + 1) (-z) = -z - z ^ 2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have hrw : -Complex.log (1 - z) - (z + z ^ 2 / 2) = -(Complex.log (1 + -z) - Complex.logTaylor (2 + 1) (-z)) := by
    rw [ht]; ring_nf
  rw [hrw, norm_neg]
  have hinv : (1 - ‖z‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 : 0 ≤ ‖z‖ ^ 3 := by positivity
  calc ‖Complex.log (1 + -z) - Complex.logTaylor (2 + 1) (-z)‖
      ≤ ‖z‖ ^ (2 + 1) * (1 - ‖z‖)⁻¹ / ((2 : ℕ) + 1 : ℝ) := h
    _ = ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := by norm_num
    _ ≤ ‖z‖ ^ 3 * 4 / 3 := by gcongr
    _ ≤ 2 * ‖z‖ ^ 3 := by nlinarith

lemma re_half (t : ℝ) : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp

lemma norm_zc_le {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖zc χ t n‖ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
  RH.DRHDoors.norm_char_mul_cpow_le χ hn (by rw [re_half])

lemma norm_zc_le_three_quarters {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖zc χ t n‖ ≤ 3 / 4 :=
  le_trans (norm_zc_le χ t (by omega)) (RH.DRHDoors.rpow_neg_le_three_quarters hn (le_refl _))

lemma one_sub_zc_ne_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {n : ℕ} (hn : 2 ≤ n) : 1 - zc χ t n ≠ 0 := by
  intro h
  have := norm_zc_le_three_quarters χ t hn
  rw [show zc χ t n = 1 by linear_combination -h, norm_one] at this
  norm_num at this

/-- **The remainders are cubic**: `‖r_n‖ ≤ 2 n^{−3/2}`. -/
theorem norm_rem_le {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (n : ℕ) :
    ‖rem χ t n‖ ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  unfold rem
  split_ifs with hp
  · have h1 := norm_neg_log_sub_le (norm_zc_le_three_quarters χ t hp.two_le)
    have h2 := norm_zc_le χ t hp.one_lt.le
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
    have h3 : ‖zc χ t n‖ ^ 3 ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc ‖zc χ t n‖ ^ 3 ≤ ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    linarith
  · rw [norm_zero]; positivity

/-- The remainders converge absolutely. -/
theorem summable_rem {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) : Summable (rem χ t) :=
  Summable.of_norm_bounded ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left 2) (norm_rem_le χ t)

/-- The log of the partial Euler product: `Σ_{p ≤ x} −log(1 − z_p) = clockSum + Σ_{n ≤ x} r_n`. -/
theorem prod_eq_exp {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) (x : ℕ) :
    ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (1 - zc χ t p)⁻¹ =
      Complex.exp (clockSum χ t x + ∑ n ∈ Finset.range (x + 1), rem χ t n) := by
  have : clockSum χ t x + ∑ n ∈ Finset.range (x + 1), rem χ t n =
      ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), -Complex.log (1 - zc χ t p) := by
    unfold clockSum rem
    rw [← Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [this, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Complex.exp_neg, Complex.exp_log (one_sub_zc_ne_zero χ t (Finset.mem_filter.mp hp).2.two_le)]

/-- **One height where the clocks add up gives a convergent Euler product.** If the clock sum converges at `t`, the partial
Euler products at `½ + it` converge to a nonzero limit. -/
theorem tendsto_prod_of_clockSum {N : ℕ} (χ : DirichletCharacter ℂ N) (t : ℝ) {C : ℂ}
    (hC : Tendsto (clockSum χ t) atTop (𝓝 C)) :
    ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) atTop (𝓝 L) := by
  have hR : Tendsto (fun x : ℕ => ∑ n ∈ Finset.range (x + 1), rem χ t n) atTop (𝓝 (∑' n, rem χ t n)) :=
    (summable_rem χ t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨Complex.exp (C + ∑' n, rem χ t n), Complex.exp_ne_zero _, ?_⟩
  show Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (1 - zc χ t p)⁻¹) atTop _
  simp_rw [prod_eq_exp]
  exact (Complex.continuous_exp.tendsto _).comp (hC.add hR)

/-- **Door: the clocks adding up at one point of the line give `L(s, χ) ≠ 0` right of the line.** -/
theorem lFunction_ne_zero_of_clockSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {t : ℝ} {C : ℂ}
    (hC : Tendsto (clockSum χ t) atTop (𝓝 C)) :
    ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨L, hL, hT⟩ := tendsto_prod_of_clockSum χ t hC
  exact RH.DRHDoors.lFunction_ne_zero_of_primeSeriesRight N χ hχ
    (RH.DRHDoors.primeSeriesRight_of_ne_zero_limit N χ t hL hT)

/-- The input, one point of the line per character: for every non-principal `χ` some height where the clock sum converges. -/
def ClockSumsAtOnePoint : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∃ (t : ℝ) (C : ℂ), Tendsto (clockSum χ t) atTop (𝓝 C)

/-- **Deep RH gives the clock sums.** The challenge's `DeepRHChar` gives, for every non-principal `χ`, a point of the line
where the clock sum converges: `ClockSumsAtOnePoint` asks no more than deep RH. -/
theorem clockSum_of_deepRHChar (h : RH.DRHDoors.DeepRHChar) : ClockSumsAtOnePoint := by
  intro N _ χ hχ
  obtain ⟨t, L, hL, hT⟩ := RH.DRHDoors.exists_ne_zero_limit N χ hχ (h N χ hχ)
  set a : ℕ → ℂ := fun n => if n.Prime then -Complex.log (1 - zc χ t n) else 0 with ha
  set A : ℕ → ℂ := fun x => ∑ n ∈ Finset.range (x + 1), a n with hA
  have hAexp : ∀ x, Complex.exp (A x) = ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), (1 - zc χ t p)⁻¹ := by
    intro x
    simp only [hA, ha]
    rw [← Finset.sum_filter, Complex.exp_sum]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Complex.exp_neg, Complex.exp_log (one_sub_zc_ne_zero χ t (Finset.mem_filter.mp hp).2.two_le)]
  have hA1 : Tendsto (fun x => Complex.exp (A x)) atTop (𝓝 L) := by
    simp_rw [hAexp]; exact hT
  have hale : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 3 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    simp only [ha]
    split_ifs with hp
    · have h34 := norm_zc_le_three_quarters χ t hp.two_le
      have h1 := RH.DRHDoors.norm_neg_log_one_sub_sub_le h34
      have h2 := norm_zc_le χ t hn
      have h4 : ‖-Complex.log (1 - zc χ t n)‖ ≤ ‖-Complex.log (1 - zc χ t n) - zc χ t n‖ + ‖zc χ t n‖ := by
        have := norm_add_le (-Complex.log (1 - zc χ t n) - zc χ t n) (zc χ t n)
        rwa [sub_add_cancel] at this
      nlinarith [norm_nonneg (zc χ t n)]
    · rw [norm_zero]; positivity
  have hstep : Tendsto (fun x => A (x + 1) - A x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℕ => 3 * (((x + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul 3
      rw [mul_zero] at this
      exact this
    refine squeeze_zero_norm (fun x => ?_) hlim
    have : A (x + 1) - A x = a (x + 1) := by
      simp only [hA]; rw [Finset.sum_range_succ _ (x + 1)]; ring
    rw [this]
    exact hale (x + 1) (by omega)
  obtain ⟨ℓ, hℓ⟩ := RH.DRHDoors.exists_tendsto_of_tendsto_exp hL hA1 hstep
  have hR : Tendsto (fun x : ℕ => ∑ n ∈ Finset.range (x + 1), rem χ t n) atTop (𝓝 (∑' n, rem χ t n)) :=
    (summable_rem χ t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨t, ℓ - ∑' n, rem χ t n, (hℓ.sub hR).congr fun x => ?_⟩
  have : A x = clockSum χ t x + ∑ n ∈ Finset.range (x + 1), rem χ t n := by
    simp only [hA, ha]
    unfold clockSum rem
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [this]; ring

/-- **Door: the clocks at one point per character, with the `ζ` form, give the GRH root's statement.** -/
theorem everyCharacter_of_clockSums (hz : RH.DRHDoors.DeepRHZeta) (hc : ClockSumsAtOnePoint) :
    RH.AlpoClose.EveryCharacter := by
  intro N _ χ s hs h1
  by_cases hχ : χ = 1
  · subst hχ
    exact RH.DRHDoors.trivChar_ne_zero_of_deepRHZeta hz N s hs (h1.resolve_left (not_not.mpr rfl))
  · obtain ⟨t, C, hC⟩ := hc N χ hχ
    exact lFunction_ne_zero_of_clockSum χ hχ hC s hs

/-! ## Counting behind the cone

Tom, 2026-11-21: "the adjustment is relatively from where it came from.. you can't measure anything realtively from behind the
previous light cone", "all the light cones behind it actually why there is infinit primes its counting behind it".

The partial product at `x` uses only the primes behind `x`, and its logarithm is fixed step by step from the previous one
(`RH.DRHDoors.exists_tendsto_of_tendsto_exp`: each step is less than `1`, so the branch never jumps by `2πi`). Counting behind
the cone also makes the next prime: the product of every prime behind `x`, plus one, has a prime factor ahead of `x`. -/

/-- **A prime ahead of the cone.** The product of the primes `≤ x`, plus one, has a prime factor `> x`. -/
theorem prime_ahead (x : ℕ) : ∃ q : ℕ, q.Prime ∧ x < q ∧
    q ∣ (∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), p) + 1 := by
  set P := ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), p
  have hP : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hne : P + 1 ≠ 1 := by omega
  refine ⟨(P + 1).minFac, Nat.minFac_prime hne, ?_, Nat.minFac_dvd _⟩
  by_contra hle
  push Not at hle
  have hq := Nat.minFac_prime hne
  have hdvdP : (P + 1).minFac ∣ P :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
  have h1 : (P + 1).minFac ∣ 1 := (Nat.dvd_add_right hdvdP).mp (Nat.minFac_dvd _)
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1)

/-- **The cones never run out.** For every `x` there is a prime beyond it, made from the primes behind it. -/
theorem primes_unbounded (x : ℕ) : ∃ q : ℕ, q.Prime ∧ x < q :=
  let ⟨q, hq, hxq, _⟩ := prime_ahead x
  ⟨q, hq, hxq⟩

end RH.ClockSum
