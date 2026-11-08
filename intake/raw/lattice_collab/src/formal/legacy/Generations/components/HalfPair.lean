import Mathlib

open Complex Finset

namespace Generations

/-!
# The positive and negative half-powers: the prime spinor (2026-10-29 (46))

Owner: "Is there also a negative half-power map we need to consider? … a new type of unit." and "What is the transcendental
between clock angles and spin?"

**The prime spinor.** Each prime at height `t` is the `SU(2)` element `U_p = diag(φ₊(p), φ₋(p))`, with positive half-power
`φ₊(p) = p^{−it/2}` (`halfClockU`, HalfPower) and negative half-power `φ₋(p) = p^{+it/2}` (`negHalfClockU`).
* `negHalf_eq_conj`, `half_mul_negHalf`: `φ₋ = conj φ₊ = φ₊⁻¹`, the second eigenvalue of `U_p`.
* `clock_eq_half_div_negHalf`: the clock is the ratio `φ₊/φ₋` (spin 1 from spin ½).
* `spin_trace`: `φ₊ + φ₋ = 2cos(t log p/2)`, the spin-½ character (survival amplitude ×2).
  `clebsch_gordan`: `(φ₊ + φ₋)² = 2 + 2cos(t log p)`, i.e. `χ_½² = χ₀ + χ₁` (½ ⊗ ½ = 0 ⊕ 1).
* `spin_gap`, `weyl_disc`: `φ₋ − φ₊ = 2i sin(t log p/2)` and `|φ₊ − φ₋|² = 4 sin²(t log p/2)`, the Weyl discriminant of
  `U_p`. It vanishes exactly at the centre `U_p = ±1` (anchored primes).
* **`sineMass_eq_weyl`**: the gate's sine mass is the weighted Weyl discriminant of the prime spinors,
  `sineMass = Σ (log p/√p)·|φ₊(p) − φ₋(p)|²/4`. The gate says the prime spinors cannot all sit near the centre `±1` of
  `SU(2)`.

**The size half-power: the mirror as the dual.**
* `frob_dual_mul`: `p^s · p^{1−s} = p` (Frobenius times dual = degree, as `F·V = q` on curves).
* `conj_cpow_ofReal`, `frob_dual_conj_on_line`, `frob_norm_on_line`: on `Re s = ½` the mirror partner `p^{1−s}` equals
  `conj(p^s)`, and `|p^s| = √p`.
* **`dual_eq_conj_iff`**: for `p > 1`, `p^{1−s} = conj(p^s) ⇔ Re s = ½`. The critical line is exactly where the mirror
  (the negative size half-power) equals the conjugate.
* **`rh_iff_mirror_eq_conj`**: RH ⇔ at every nontrivial zero `ρ`, `2^{1−ρ} = conj(2^ρ)`.

**The irrational between the clocks.**
* `log_relation_trivial`: for distinct primes, `a·log p = b·log q` with naturals forces `a = b = 0`.
* **`no_common_unit_clock`**: no real `c` makes two distinct prime clocks integer powers of one unit clock
  (`log p = a c`, `log q = b c`). Function fields have such a unit (`log N(P) = deg P · log q`); ℚ does not. The unit
  the gate needs cannot be a number.
* **`log_ratio_irrational`**: `log q/log p` is irrational. It is the ratio of the two spins' precession rates.
-/

/-- The negative half-power `p^{+it/2}` in the coordinate `u = log p`. -/
noncomputable def negHalfClockU (t u : ℝ) : ℂ := Complex.exp ((t / 2 * u) * Complex.I)

lemma halfClockU_eq (t u : ℝ) :
    halfClockU t u = (Real.cos (t * u / 2) : ℂ) - (Real.sin (t * u / 2) : ℂ) * I := by
  unfold halfClockU
  rw [show (-((t : ℂ) / 2 * u) * I : ℂ) = ((-(t * u / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma negHalfClockU_eq (t u : ℝ) :
    negHalfClockU t u = (Real.cos (t * u / 2) : ℂ) + (Real.sin (t * u / 2) : ℂ) * I := by
  unfold negHalfClockU
  rw [show ((t : ℂ) / 2 * u * I : ℂ) = ((t * u / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem negHalf_eq_conj (t u : ℝ) : negHalfClockU t u = (starRingEnd ℂ) (halfClockU t u) := by
  rw [halfClockU_eq, negHalfClockU_eq, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem half_mul_negHalf (t u : ℝ) : halfClockU t u * negHalfClockU t u = 1 := by
  unfold halfClockU negHalfClockU
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  ring

theorem clock_eq_half_div_negHalf (t u : ℝ) : clockU t u = halfClockU t u / negHalfClockU t u := by
  unfold clockU halfClockU negHalfClockU
  rw [eq_div_iff (Complex.exp_ne_zero _), ← Complex.exp_add]
  congr 1; ring

theorem spin_trace (t u : ℝ) : halfClockU t u + negHalfClockU t u = 2 * (Real.cos (t * u / 2) : ℂ) := by
  rw [halfClockU_eq, negHalfClockU_eq]; ring

theorem spin_gap (t u : ℝ) : negHalfClockU t u - halfClockU t u = 2 * I * (Real.sin (t * u / 2) : ℂ) := by
  rw [halfClockU_eq, negHalfClockU_eq]; ring

theorem clebsch_gordan (t u : ℝ) :
    (halfClockU t u + negHalfClockU t u) ^ 2 = 2 + 2 * (Real.cos (t * u) : ℂ) := by
  rw [spin_trace]
  have h := Real.cos_sq (t * u / 2)
  rw [show 2 * (t * u / 2) = t * u by ring] at h
  have hr : (2 * Real.cos (t * u / 2)) ^ 2 = 2 + 2 * Real.cos (t * u) := by rw [mul_pow, h]; ring
  exact_mod_cast hr

theorem weyl_disc (t u : ℝ) :
    Complex.normSq (halfClockU t u - negHalfClockU t u) = 4 * Real.sin (t * u / 2) ^ 2 := by
  rw [halfClockU_eq, negHalfClockU_eq,
    show (Real.cos (t * u / 2) : ℂ) - (Real.sin (t * u / 2) : ℂ) * I -
        ((Real.cos (t * u / 2) : ℂ) + (Real.sin (t * u / 2) : ℂ) * I) =
        ((-2 * Real.sin (t * u / 2) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I]
  ring

/-- **The sine mass is the weighted Weyl discriminant of the prime spinors.** -/
theorem sineMass_eq_weyl (N : ℕ) (t : ℝ) :
    sineMass N t = ∑ p ∈ primesUpTo N,
      gw p * Complex.normSq (halfClockU t (Real.log p) - negHalfClockU t (Real.log p)) / 4 := by
  unfold sineMass
  refine sum_congr rfl fun p _ => ?_
  rw [weyl_disc]; ring

theorem frob_dual_mul {p : ℝ} (hp : 0 < p) (s : ℂ) : (p : ℂ) ^ s * (p : ℂ) ^ (1 - s) = p := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← Complex.cpow_add _ _ hp0, show s + (1 - s) = 1 by ring, Complex.cpow_one]

lemma conj_cpow_ofReal {p : ℝ} (hp : 0 < p) (s : ℂ) :
    (starRingEnd ℂ) ((p : ℂ) ^ s) = (p : ℂ) ^ ((starRingEnd ℂ) s) := by
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.cpow_def_of_ne_zero hpc, Complex.cpow_def_of_ne_zero hpc, ← Complex.exp_conj, map_mul,
    ← Complex.ofReal_log hp.le, Complex.conj_ofReal]

theorem frob_dual_conj_on_line {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * I)) = (starRingEnd ℂ) ((p : ℂ) ^ ((1 / 2 : ℂ) + t * I)) := by
  rw [conj_cpow_ofReal hp]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

theorem frob_norm_on_line {p : ℝ} (hp : 0 < p) (t : ℝ) :
    ‖(p : ℂ) ^ ((1 / 2 : ℂ) + t * I)‖ = Real.sqrt p := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp [Real.sqrt_eq_rpow]

/-- **The mirror equals the conjugate exactly on the critical line.** -/
theorem dual_eq_conj_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    (p : ℂ) ^ (1 - s) = (starRingEnd ℂ) ((p : ℂ) ^ s) ↔ s.re = 1 / 2 := by
  have hp0 : 0 < p := by linarith
  rw [conj_cpow_ofReal hp0]
  constructor
  · intro h
    have hn := congrArg norm h
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.norm_cpow_eq_rpow_re_of_pos hp0] at hn
    simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hn
    have h1 := (Real.rpow_le_rpow_left_iff hp).1 hn.le
    have h2 := (Real.rpow_le_rpow_left_iff hp).1 hn.ge
    linarith
  · intro h
    congr 1
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]; ring

/-- **RH is "mirror = conjugate" at every nontrivial zero.** -/
theorem rh_iff_mirror_eq_conj : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ((2 : ℝ) : ℂ) ^ (1 - s) = (starRingEnd ℂ) (((2 : ℝ) : ℂ) ^ s) := by
  unfold RiemannHypothesis
  constructor
  · intro h s h0 h1 h2; exact (dual_eq_conj_iff (by norm_num) s).2 (h s h0 h1 h2)
  · intro h s h0 h1 h2; exact (dual_eq_conj_iff (by norm_num) s).1 (h s h0 h1 h2)

/-- Distinct primes satisfy no clock relation `a·log p = b·log q` except the trivial one. -/
theorem log_relation_trivial {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (h : (a : ℝ) * Real.log p = b * Real.log q) : a = 0 ∧ b = 0 := by
  have key : Real.log ((p : ℝ) ^ a) = Real.log ((q : ℝ) ^ b) := by rw [Real.log_pow, Real.log_pow, h]
  have h1 : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by exact_mod_cast hp.pos) a
  have h2 : (0 : ℝ) < (q : ℝ) ^ b := pow_pos (by exact_mod_cast hq.pos) b
  have heq : (p : ℝ) ^ a = (q : ℝ) ^ b := Real.log_injOn_pos (Set.mem_Ioi.mpr h1) (Set.mem_Ioi.mpr h2) key
  have heqN : p ^ a = q ^ b := by exact_mod_cast heq
  by_cases ha : a = 0
  · subst ha
    refine ⟨rfl, ?_⟩
    by_contra hb
    rw [pow_zero] at heqN
    have := Nat.one_lt_pow hb hq.one_lt
    omega
  · exfalso
    have hdvd : p ∣ q ^ b := heqN ▸ dvd_pow_self p ha
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hdvd))

/-- **No common unit clock:** two distinct prime clocks are never integer powers of one clock `e^{−itc}`. -/
theorem no_common_unit_clock {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c : ℝ) (a b : ℕ) :
    ¬ (Real.log p = a * c ∧ Real.log q = b * c) := by
  rintro ⟨ha, hb⟩
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hrel : (b : ℝ) * Real.log p = a * Real.log q := by rw [ha, hb]; ring
  have := (log_relation_trivial hp hq hpq hrel).2
  subst this
  rw [Nat.cast_zero, zero_mul] at ha
  linarith

/-- **The ratio of two prime clock speeds is irrational.** -/
theorem log_ratio_irrational {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.log q / Real.log p) := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [div_eq_div_iff hlp.ne' hbR] at hab
  have h1 : (b : ℝ) * Real.log q = a * Real.log p := by linarith
  have h2 : ((b.natAbs : ℕ) : ℝ) * Real.log q = ((a.natAbs : ℕ) : ℝ) * Real.log p := by
    have := congrArg abs h1
    rw [abs_mul, abs_mul, abs_of_pos hlq, abs_of_pos hlp] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    exact this
  exact hb (Int.natAbs_eq_zero.mp (log_relation_trivial hq hp (Ne.symm hpq) h2).1)

end Generations
