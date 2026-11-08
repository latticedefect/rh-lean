import Mathlib

/-!
# The echo identity: every prime echoes the pole (piece (ii), 2026-10-28 (13))

ζ's protection splits (2026-10-26) into (i) no interior sources (single species; `selfRatio_no_bubble`) and
(ii) the prime echoes anchored at the pole and matched to the lens. This file makes (ii) exact.

* `cauchy_comb`: `Σ_{n ∈ ℤ} a/((x-n)² + a²) = π sinh(πa) cosh(πa)/(sin²(πx) + sinh²(πa))`, from Mathlib's
  cotangent series (`cot_series_rep'`), by taking imaginary parts at `x + ia`.
* `echoBump u = (1/2)/(u² + 1/4)`: π times the Cauchy kernel of width ½, with total mass π.
* **`factor_speed_echo`**: with `r = e^{-ℓ/2}`, the phase speed `ℓ (r cos ψ - r²)/(1 - 2r cos ψ + r²)` of one Euler
  factor equals `Σ_m echoBump((ψ - 2πm)/ℓ) - ℓ/2`: a comb of bumps at the echoes `ψ ∈ 2πℤ` minus its mean.
* **`prime_speed_echo`**: for a prime, `ψ = t log p`, so the bumps sit at `t ∈ (2π/log p)ℤ`. Every prime's comb has
  a bump at `t = 0`, the pole. A random phase `φ_p` (Haar) would move them to `(2πm + φ_p)/log p`, which is the
  same identity at `ψ = t log p - φ_p`.
* **`hasDerivAt_zetaSievePhase_echo`**: the sieve clock runs at
  `Φ_X'(t) = θ'(t) + Σ_{p ≤ X} (log p)/2 - Σ_{p ≤ X} Σ_m echoBump(t - 2πm/log p)`.
  That is the lens speed, plus half the Chebyshev sum, minus π times the Cauchy-smoothed count of the prime echoes.
  Until now this was the ledger's "free field, exactly", checked only numerically (2026-10-26).
* **`echo_lattices_meet_only_at_zero`** (+ `zero_is_common_echo`): two distinct primes have no common echo except
  `t = 0`. Their dark lattices meet only at the anchor; this is unique factorization in height language
  (2026-10-28 (20)).
-/

open Complex

namespace Generations


lemma im_one_div_ofReal_add (u a : ℝ) :
    (1 / ((u : ℂ) + a * I)).im = -a / (u ^ 2 + a ^ 2) := by
  rw [one_div, Complex.inv_im]
  simp [Complex.normSq_apply]
  ring

/-- `-Im cot(u + v i) = sinh v cosh v / (sin² u + sinh² v)` for `v > 0`. -/
lemma neg_im_cot (u v : ℝ) (hv : 0 < v) :
    -(Complex.cot ((u : ℂ) + v * I)).im =
      Real.sinh v * Real.cosh v / (Real.sin u ^ 2 + Real.sinh v ^ 2) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.sin_add_mul_I, Complex.cos_add_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  rw [Complex.div_im]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, zero_sub, neg_mul]
  have hs : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have hsc := Real.sin_sq_add_cos_sq u
  have hch := Real.cosh_sq_sub_sinh_sq v
  have hden : Real.sin u * Real.cosh v * (Real.sin u * Real.cosh v) +
      Real.cos u * Real.sinh v * (Real.cos u * Real.sinh v) = Real.sin u ^ 2 + Real.sinh v ^ 2 := by
    linear_combination (Real.sin u ^ 2) * hch + (Real.sinh v ^ 2) * hsc
  have hpos : 0 < Real.sin u ^ 2 + Real.sinh v ^ 2 := by positivity
  rw [hden, ← sub_div, ← neg_div, div_left_inj' hpos.ne']
  linear_combination (Real.sinh v * Real.cosh v) * hsc

/-- **The Cauchy comb.** For `a > 0`,
`Σ_{n ∈ ℤ} a/((x-n)² + a²) = π sinh(πa) cosh(πa) / (sin²(πx) + sinh²(πa))`. -/
theorem cauchy_comb (x : ℝ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : ℤ => a / ((x - n) ^ 2 + a ^ 2))
      (Real.pi * (Real.sinh (Real.pi * a) * Real.cosh (Real.pi * a) /
        (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * a) ^ 2))) := by
  set f : ℤ → ℝ := fun n => a / ((x - n) ^ 2 + a ^ 2) with hf
  set z : ℂ := (x : ℂ) + a * I with hzdef
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp [hzdef] at h
    linarith
  have hS : HasSum (cotTerm z) ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) := by
    rw [cot_series_rep' hz]; exact (summable_cotTerm hz).hasSum
  have hterm : ∀ n : ℕ, (cotTerm z n).im = -(f ((n : ℤ) + 1) + f (-((n : ℤ) + 1))) := by
    intro n
    have e1 : z - ((n : ℂ) + 1) = ((x - ((n : ℝ) + 1) : ℝ) : ℂ) + a * I := by
      rw [hzdef]; push_cast; ring
    have e2 : z + ((n : ℂ) + 1) = ((x + ((n : ℝ) + 1) : ℝ) : ℂ) + a * I := by
      rw [hzdef]; push_cast; ring
    simp only [cotTerm, Complex.add_im, e1, e2, im_one_div_ofReal_add, hf]
    push_cast
    rw [show x - -((n : ℝ) + 1) = x + ((n : ℝ) + 1) by ring]
    ring
  have hg : HasSum (fun n : ℕ => f ((n : ℤ) + 1) + f (-((n : ℤ) + 1)))
      (-((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z).im) := by
    have h := (Complex.hasSum_im hS).neg
    simp only [hterm, neg_neg] at h
    exact h
  have hnn : ∀ n : ℤ, 0 ≤ f n := fun n => by rw [hf]; positivity
  have h1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun n => hnn _) (fun n => le_add_of_nonneg_right (hnn _)) hg.summable
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => hnn _) (fun n => le_add_of_nonneg_left (hnn _)) hg.summable
  have hfull := HasSum.of_add_one_of_neg_add_one h1.hasSum h2.hasSum
  have hsum : (∑' n : ℕ, f ((n : ℤ) + 1)) + ∑' n : ℕ, f (-((n : ℤ) + 1)) =
      -((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z).im := by
    rw [← h1.tsum_add h2]; exact hg.tsum_eq
  have hz0 : (1 / z).im = -f 0 := by
    rw [hzdef, im_one_div_ofReal_add, hf]; simp only [Int.cast_zero, sub_zero]; ring
  have hcot : ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)).im =
      -(Real.pi * (Real.sinh (Real.pi * a) * Real.cosh (Real.pi * a) /
        (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * a) ^ 2))) := by
    have e : (Real.pi : ℂ) * z = ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * a : ℝ) : ℂ) * I := by
      rw [hzdef]; push_cast; ring
    rw [e, Complex.im_ofReal_mul, ← neg_im_cot _ _ (by positivity)]
    ring
  rw [Complex.sub_im, hcot, hz0] at hsum
  convert hfull using 1
  linarith

/-- The echo bump `π·P_{1/2}(u) = (1/2)/(u² + 1/4)`: π times the Cauchy kernel of width `1/2`. -/
noncomputable def echoBump (u : ℝ) : ℝ := (1 / 2) / (u ^ 2 + 1 / 4)

/-- **The echo comb.** For `ℓ > 0` and any real angle `ψ`,
`Σ_{m ∈ ℤ} echoBump((ψ - 2πm)/ℓ) = (ℓ/2)·sinh(ℓ/4) cosh(ℓ/4) / (sin²(ψ/2) + sinh²(ℓ/4))`. -/
theorem echo_comb {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : ℝ) :
    HasSum (fun m : ℤ => echoBump ((ψ - 2 * Real.pi * m) / ℓ))
      (ℓ / 2 * (Real.sinh (ℓ / 4) * Real.cosh (ℓ / 4) /
        (Real.sin (ψ / 2) ^ 2 + Real.sinh (ℓ / 4) ^ 2))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have ha : 0 < ℓ / (4 * Real.pi) := by positivity
  have h := (cauchy_comb (ψ / (2 * Real.pi)) ha).mul_left (ℓ / (2 * Real.pi))
  have e1 : Real.pi * (ℓ / (4 * Real.pi)) = ℓ / 4 := by field_simp
  have e2 : Real.pi * (ψ / (2 * Real.pi)) = ψ / 2 := by field_simp
  rw [e1, e2] at h
  convert h using 1
  · funext m
    unfold echoBump
    have hd1 : 0 < ((ψ - 2 * Real.pi * m) / ℓ) ^ 2 + 1 / 4 := by positivity
    have hd2 : 0 < (ψ / (2 * Real.pi) - m) ^ 2 + (ℓ / (4 * Real.pi)) ^ 2 := by positivity
    have hD : 0 < 4 * (ψ - 2 * Real.pi * m) ^ 2 + ℓ ^ 2 := by positivity
    have L : (1 / 2) / (((ψ - 2 * Real.pi * m) / ℓ) ^ 2 + 1 / 4) =
        2 * ℓ ^ 2 / (4 * (ψ - 2 * Real.pi * m) ^ 2 + ℓ ^ 2) := by
      rw [div_eq_div_iff hd1.ne' hD.ne']; field_simp; ring
    have R : ℓ / (2 * Real.pi) * (ℓ / (4 * Real.pi) / ((ψ / (2 * Real.pi) - m) ^ 2 + (ℓ / (4 * Real.pi)) ^ 2)) =
        2 * ℓ ^ 2 / (4 * (ψ - 2 * Real.pi * m) ^ 2 + ℓ ^ 2) := by
      rw [← mul_div_assoc, div_eq_div_iff hd2.ne' hD.ne']; field_simp; ring
    rw [L, R]
  · field_simp

/-- `cos ψ = 1 - 2 sin²(ψ/2)`. -/
lemma cos_eq_one_sub_two_sin_sq_half (ψ : ℝ) : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (ψ / 2)
  rw [show ψ = 2 * (ψ / 2) by ring, Real.cos_two_mul]
  rw [show 2 * (ψ / 2) / 2 = ψ / 2 by ring]
  linear_combination 2 * h

/-- **The echo identity (one Euler factor).** With `r = e^{-ℓ/2}`, the phase speed of the factor
`(1 - r e^{-iψ})⁻¹` (`hasDerivAt_factorPhase`) is a comb of Cauchy bumps at the echoes `ψ ∈ 2πℤ`, minus its
mean `ℓ/2`:  `ℓ (r cos ψ - r²)/(1 - 2r cos ψ + r²) = Σ_m echoBump((ψ - 2πm)/ℓ) - ℓ/2`. -/
theorem factor_speed_echo {ℓ : ℝ} (hℓ : 0 < ℓ) (ψ : ℝ) :
    HasSum (fun m : ℤ => echoBump ((ψ - 2 * Real.pi * m) / ℓ))
      (ℓ * (Real.exp (-(ℓ / 2)) * Real.cos ψ - Real.exp (-(ℓ / 2)) ^ 2) /
        (1 - 2 * Real.exp (-(ℓ / 2)) * Real.cos ψ + Real.exp (-(ℓ / 2)) ^ 2) + ℓ / 2) := by
  convert echo_comb hℓ ψ using 1
  set E := Real.exp (ℓ / 4) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hr : Real.exp (-(ℓ / 2)) = (E⁻¹) ^ 2 := by
    rw [hE, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsh : Real.sinh (ℓ / 4) = (E - E⁻¹) / 2 := by rw [Real.sinh_eq, hE, Real.exp_neg]
  have hch : Real.cosh (ℓ / 4) = (E + E⁻¹) / 2 := by rw [Real.cosh_eq, hE, Real.exp_neg]
  have hE1 : 1 < E := by rw [hE]; exact Real.one_lt_exp_iff.mpr (by positivity)
  rw [hr, hsh, hch, cos_eq_one_sub_two_sin_sq_half ψ]
  set S := Real.sin (ψ / 2)
  have hd : 0 < 1 - 2 * E⁻¹ ^ 2 * (1 - 2 * S ^ 2) + (E⁻¹ ^ 2) ^ 2 := by
    have : 1 - 2 * E⁻¹ ^ 2 * (1 - 2 * S ^ 2) + (E⁻¹ ^ 2) ^ 2 = (1 - E⁻¹ ^ 2) ^ 2 + 4 * E⁻¹ ^ 2 * S ^ 2 := by
      ring
    rw [this]
    have : E⁻¹ ^ 2 < 1 := by
      have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE1
      nlinarith [inv_pos.mpr hE0]
    nlinarith [sq_nonneg S, sq_pos_of_pos (sub_pos.mpr this), inv_pos.mpr hE0]
  have hd' : 0 < S ^ 2 + ((E - E⁻¹) / 2) ^ 2 := by
    have : 0 < E - E⁻¹ := by
      have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ hE1
      linarith
    positivity
  have hE0' : E ≠ 0 := hE0.ne'
  rw [div_add' _ _ _ hd.ne', ← mul_div_assoc, div_eq_div_iff hd.ne' hd'.ne']
  field_simp
  ring


/-- `p^{-1/2} = e^{-(log p)/2}`. -/
lemma prime_r_eq_exp {p : ℕ} (hp : p.Prime) : (√(p : ℝ))⁻¹ = Real.exp (-(Real.log p / 2)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0, ← Real.exp_neg]
  congr 1; ring

/-- **Each prime echoes the pole.** On the critical line the phase speed of the Euler factor at `p`
(`hasDerivAt_factorPhase` with `r = p^{-1/2}`, `ℓ = log p`) is the comb of echo bumps at `t ∈ (2π/log p)ℤ`,
all anchored at the pole `t = 0`, minus the mean `log p / 2`. -/
theorem prime_speed_echo {p : ℕ} (hp : p.Prime) (t : ℝ) :
    HasSum (fun m : ℤ => echoBump (t - 2 * Real.pi * m / Real.log p))
      (Real.log p * ((√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) - (√(p : ℝ))⁻¹ ^ 2) /
        (1 - 2 * (√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) + (√(p : ℝ))⁻¹ ^ 2) + Real.log p / 2) := by
  have hl : 0 < Real.log p := Real.log_pos (prime_one_lt hp)
  rw [prime_r_eq_exp hp]
  convert factor_speed_echo hl (Real.log p * t) using 1
  funext m
  congr 1
  field_simp

/-- **The free field, exactly.** ζ's sieve clock at depth `X` runs at
`Φ_X'(t) = θ'(t) + Σ_{p ≤ X} (log p)/2 - Σ_{p ≤ X} Σ_{m ∈ ℤ} echoBump(t - 2πm/log p)`. -/
theorem hasDerivAt_zetaSievePhase_echo (X : ℕ) (t : ℝ) :
    HasDerivAt (zetaSievePhase X)
      (rsThetaD t + ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime, Real.log p / 2 -
        ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
          ∑' m : ℤ, echoBump (t - 2 * Real.pi * m / Real.log p)) t := by
  have hP : HasDerivAt (primePhase X) (∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
      Real.log p * ((√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) - (√(p : ℝ))⁻¹ ^ 2) /
        (1 - 2 * (√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) + (√(p : ℝ))⁻¹ ^ 2)) t := by
    unfold primePhase
    exact HasDerivAt.fun_sum (fun p hp =>
      hasDerivAt_factorPhase prime_r_nonneg (prime_r_lt_one (Finset.mem_filter.mp hp).2) t)
  have hZ : zetaSievePhase X = fun x => rsTheta x - primePhase X x := rfl
  rw [hZ]
  have hsum : ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
        ∑' m : ℤ, echoBump (t - 2 * Real.pi * m / Real.log p) =
      ∑ p ∈ (Finset.range (X + 1)).filter Nat.Prime,
        (Real.log p * ((√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) - (√(p : ℝ))⁻¹ ^ 2) /
          (1 - 2 * (√(p : ℝ))⁻¹ * Real.cos (Real.log p * t) + (√(p : ℝ))⁻¹ ^ 2) + Real.log p / 2) :=
    Finset.sum_congr rfl fun p hp => (prime_speed_echo (Finset.mem_filter.mp hp).2 t).tsum_eq
  rw [hsum, Finset.sum_add_distrib]
  convert (hasDerivAt_rsTheta t).sub hP using 1
  ring

/-! ### The anchor law: two primes' dark lattices meet only at 0 -/


/-- Positive powers of distinct primes never coincide. -/
lemma prime_pow_ne_prime_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ} (ha : 0 < a) :
    p ^ a ≠ q ^ b := by
  intro h
  have hdvd : p ∣ q ^ b := by rw [← h]; exact dvd_pow_self p ha.ne'
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))

/-- **The anchor law (dark lattices of two primes).** The echo lattice of `p` is the set of heights `t` with
`t·log p ∈ 2πℤ`, where `p^{it} = 1`. Two distinct primes share no echo except `t = 0`: their dark lattices meet only at
the anchor. This is unique factorization: a common echo `t ≠ 0` would force `p^n = q^m` with `n, m ≠ 0`. -/
theorem echo_lattices_meet_only_at_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {t : ℝ} {m n : ℤ} (h1 : t * Real.log p = 2 * Real.pi * m) (h2 : t * Real.log q = 2 * Real.pi * n) :
    t = 0 := by
  by_contra ht
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- n·log p = m·log q
  have key : (n : ℝ) * Real.log p = (m : ℝ) * Real.log q := by
    have e1 : (m : ℝ) = t * Real.log p / (2 * Real.pi) := by field_simp; linarith
    have e2 : (n : ℝ) = t * Real.log q / (2 * Real.pi) := by field_simp; linarith
    rw [e1, e2]; ring
  have hm : m ≠ 0 := by
    rintro rfl
    have h0 : t * Real.log p = 0 := by rw [h1]; simp
    rcases mul_eq_zero.mp h0 with h | h
    · exact ht h
    · linarith
  -- n and m have the same sign; reduce to positive naturals
  have hsign : 0 < (n : ℝ) * (m : ℝ) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have : (n : ℝ) * Real.log p * (m : ℝ) = (m : ℝ) ^ 2 * Real.log q := by rw [key]; ring
    have hpos : 0 < (m : ℝ) ^ 2 * Real.log q := by positivity
    nlinarith
  have hnat : ∀ a b : ℕ, 0 < a → 0 < b → (a : ℝ) * Real.log p = (b : ℝ) * Real.log q → False := by
    intro a b ha hb hab
    have hpow : ((p ^ a : ℕ) : ℝ) = ((q ^ b : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos hp.pos a))
        (Set.mem_Ioi.mpr (by exact_mod_cast pow_pos hq.pos b))
      push_cast
      rw [Real.log_pow, Real.log_pow, hab]
    exact prime_pow_ne_prime_pow hp hq hpq ha (by exact_mod_cast hpow)
  rcases lt_or_gt_of_ne hm with hmneg | hmpos
  · -- both negative
    have hnneg : n < 0 := by
      have : (n : ℝ) < 0 := by
        have hm0 : (m : ℝ) < 0 := by exact_mod_cast hmneg
        nlinarith
      exact_mod_cast this
    apply hnat n.natAbs m.natAbs (by omega) (by omega)
    have hn' : ((n.natAbs : ℕ) : ℝ) = -(n : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hnneg)]
    have hm' : ((m.natAbs : ℕ) : ℝ) = -(m : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hmneg)]
    rw [hn', hm']; linarith
  · have hnpos : 0 < n := by
      have : (0 : ℝ) < n := by
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hmpos
        nlinarith
      exact_mod_cast this
    apply hnat n.natAbs m.natAbs (by omega) (by omega)
    have hn' : ((n.natAbs : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnpos)]
    have hm' : ((m.natAbs : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hmpos)]
    rw [hn', hm']; linarith

/-- Non-vacuity: `t = 0` is a common echo of every pair of primes (the anchor). -/
theorem zero_is_common_echo (p q : ℕ) :
    (0 : ℝ) * Real.log p = 2 * Real.pi * (0 : ℤ) ∧ (0 : ℝ) * Real.log q = 2 * Real.pi * (0 : ℤ) := by
  simp

end Generations
