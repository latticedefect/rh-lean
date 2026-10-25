import RHClose.HadamardStripGeneral

/-!
# RHClose.JensenEntire — Jensen's theorem on the zeros of derivatives, for real entire functions of order one

The **Jensen disk** of a non-real point `u` is the disk with diameter `[u, ū]`. **Jensen's theorem** (J. L. W. V.
Jensen 1913; Ki–Kim–Lee 2009, Theorem 2.5): for a real entire function of genus `1*`, at a non-real point `c` outside
every Jensen disk of the zeros, `Im(F'(c)/F(c))·Im c < 0`, so no non-real zero of `F'` lies there. Here for any
real `E : GrowthEntire` (today's general Hadamard factorization):

* `summable_zterm`, `logDeriv_eq_real_add` — `F'/F = B + Σ m_u(1/(c − u) + 1/u)` with `B` real (`hadamard_B_real`);
* `pair_im_mul_nonpos` — one conjugate pair outside its Jensen disk:
  `(Im 1/(c−u) + Im 1/(c−ū))·Im c = −2(Im c)²((Re c − Re u)² + (Im c)² − (Im u)²)/(|c−u|²|c−ū|²) ≤ 0`;
* **`im_logDeriv_mul_im_nonpos`** — the theorem (sign form), summing the pairs over the zero set through the conjugation
  permutation `conjZeroEquiv`;
* **`exists_zero_jensen_disk`** — Ki–Kim–Lee's Corollary: a non-real zero `z₁` of `(z − a)F − 2μF'` (`μ > 0`, `a` real)
  lies in the Jensen disk of a zero `z₀` of `F` in the upper half-plane. This is the step of their Theorem 2.7's chain
  (`KKLStrict.KKLStrictShrink`): `(z − a)h − 2μh' = −2μ e^{(z−a)²/4μ}(e^{−(z−a)²/4μ}h)'`.

Corpus: `NewmanMonotone.im_logDeriv_mul_im_neg` is the polynomial, real-root case. The other `Jensen` hits in the five
trees are Jensen's *formula* (zero counting: `HadamardGeneral.zeroCount`, `Xi.xi_zeroCount_of_growth`) or search notes
(`DeBruijnBudget.lean:46`, `LeeYangBridge.lean:52`); no Jensen disk theorem for entire functions. Stands on
`RHClose/HadamardGeneral.lean` (`logDeriv_xiProduct`, `xiZeros_summable_divisor_inv_sq`, `xiDivisor_nonneg`) and
`RHClose/HadamardStripGeneral.lean` (`hadamard_B_real`, `conjZeroEquiv`, `divisor_conj`, `F_zero_conj`).
-/

namespace RHClose.JensenEntire

open Complex RHClose.HadamardGeneral RHClose.HadamardStripGeneral

noncomputable section

variable {E : GrowthEntire}

/-- The Hadamard zero-sum terms `m_u (1/(s − u) + 1/u)`. -/
def zterm (E : GrowthEntire) (s : ℂ) (u : XiZeros E) : ℂ :=
  ((xiDivisor E u.val : ℂ)) * (1 / (s - u.val) + 1 / u.val)

theorem summable_zterm {s : ℂ} (hs : E.F s ≠ 0) : Summable (zterm E s) := by
  have hne : ∀ u : (XiZeros E), s ≠ u.val := fun u h => hs (h ▸ u.property)
  apply Summable.of_norm_bounded_eventually
    (g := fun u : (XiZeros E) => (2 * ‖s‖) * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2))
    ((xiZeros_summable_divisor_inv_sq (E := E)).mul_left (2 * ‖s‖))
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset ((xiZeros_finite_norm_le (E := E)) (2 * ‖s‖ + 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
  have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
  have hu0' : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero (E := E)) u
  have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
    field_simp
    ring
  have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
    have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
      calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
        _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
    linarith [hN.le]
  have hZnn : (0 : ℝ) ≤ ((xiDivisor E) u.val : ℝ) := (xiDivisor_nonneg (E := E)) u.val
  unfold zterm
  calc ‖((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
      = ((xiDivisor E) u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
        rw [norm_mul]
        congr 1
        rw [show (((xiDivisor E) u.val : ℤ) : ℂ) = ((((xiDivisor E) u.val : ℤ) : ℝ) : ℂ) by
          push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hZnn]
    _ = ((xiDivisor E) u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
        rw [hcollapse, norm_div, norm_mul]
    _ ≤ ((xiDivisor E) u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
        apply mul_le_mul_of_nonneg_left _ hZnn
        apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
        exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
    _ = (2 * ‖s‖) * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
        field_simp

/-- **One conjugate pair, outside its Jensen disk.** If `(Im u)² ≤ (Re c − Re u)² + (Im c)²`, the pair
`u, ū` pulls `Im(1/(c−u) + 1/(c−ū))` against `Im c`. -/
theorem pair_im_mul_nonpos (c u : ℂ) (hcu : c ≠ u) (hcu' : c ≠ (starRingEnd ℂ) u)
    (hout : u.im ^ 2 ≤ (c.re - u.re) ^ 2 + c.im ^ 2) :
    ((1 / (c - u)).im + (1 / (c - (starRingEnd ℂ) u)).im) * c.im ≤ 0 := by
  have hd : c - u ≠ 0 := sub_ne_zero.mpr hcu
  have he : c - (starRingEnd ℂ) u ≠ 0 := sub_ne_zero.mpr hcu'
  have hNd : 0 < Complex.normSq (c - u) := Complex.normSq_pos.mpr hd
  have hNe : 0 < Complex.normSq (c - (starRingEnd ℂ) u) := Complex.normSq_pos.mpr he
  rw [one_div, one_div, Complex.inv_im, Complex.inv_im]
  have hNd' : Complex.normSq (c - u) = (c.re - u.re) ^ 2 + (c.im - u.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hNe' : Complex.normSq (c - (starRingEnd ℂ) u) = (c.re - u.re) ^ 2 + (c.im + u.im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hdim : (c - u).im = c.im - u.im := by simp
  have heim : (c - (starRingEnd ℂ) u).im = c.im + u.im := by simp
  rw [hdim, heim]
  rw [hNd'] at hNd ⊢
  rw [hNe'] at hNe ⊢
  have key : (-(c.im - u.im) / ((c.re - u.re) ^ 2 + (c.im - u.im) ^ 2) +
      -(c.im + u.im) / ((c.re - u.re) ^ 2 + (c.im + u.im) ^ 2)) * c.im =
      -(2 * c.im ^ 2 * ((c.re - u.re) ^ 2 + c.im ^ 2 - u.im ^ 2)) /
        (((c.re - u.re) ^ 2 + (c.im - u.im) ^ 2) * ((c.re - u.re) ^ 2 + (c.im + u.im) ^ 2)) := by
    field_simp
    ring
  rw [key]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have : 0 ≤ (c.re - u.re) ^ 2 + c.im ^ 2 - u.im ^ 2 := by linarith
  nlinarith [sq_nonneg c.im]

section Real

variable (hreal : ∀ s : ℂ, E.F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E.F s))
include hreal

/-- The log-derivative with the real exponential slope. -/
theorem logDeriv_eq_real_add {s : ℂ} (hs : E.F s ≠ 0) :
    ∃ B : ℝ, logDeriv E.F s = (B : ℂ) + ∑' u : XiZeros E, zterm E s u := by
  obtain ⟨A, B, hAB⟩ := hadamard_B_real hreal
  refine ⟨B, ?_⟩
  have hPne : (xiProduct E) s ≠ 0 := (xiProduct_ne_zero (E := E)) hs
  have hfun : E.F = fun z => Complex.exp (A + (B : ℂ) * z) * (xiProduct E) z := funext hAB
  have h1 : logDeriv E.F s = (B : ℂ) + logDeriv (xiProduct E) s := by
    conv_lhs => rw [hfun]
    rw [logDeriv_mul (f := fun z => Complex.exp (A + (B : ℂ) * z)) (g := (xiProduct E)) s
      (Complex.exp_ne_zero _) hPne (by fun_prop) ((xiProduct_differentiable (E := E)) s)]
    congr 1
    have hcomp : (fun z : ℂ => Complex.exp (A + (B : ℂ) * z))
        = fun z => Complex.exp A * Complex.exp ((B : ℂ) * z) := by
      funext z
      rw [← Complex.exp_add]
    rw [hcomp, logDeriv_const_mul s (Complex.exp A) (Complex.exp_ne_zero A), logDeriv_exp_mul]
  rw [h1, (logDeriv_xiProduct (E := E)) hs]
  rfl

/-- **Jensen's theorem** (Ki–Kim–Lee Theorem 2.5, the sign form) for a real `GrowthEntire` function: if the
non-real point `c` lies outside the Jensen disk of every zero, `Im(F'(c)/F(c))·Im c ≤ 0`. -/
theorem im_logDeriv_mul_im_nonpos {c : ℂ} (hc : c.im ≠ 0)
    (hout : ∀ u : ℂ, E.F u = 0 → u.im ^ 2 < (c.re - u.re) ^ 2 + c.im ^ 2) :
    (logDeriv E.F c).im * c.im ≤ 0 := by
  have hFc : E.F c ≠ 0 := by
    intro h
    have := hout c h
    simp at this
  obtain ⟨B, hB⟩ := logDeriv_eq_real_add hreal hFc
  have hsum := summable_zterm (E := E) hFc
  set σ := conjZeroEquiv hreal with hσ
  set g : XiZeros E → ℝ := fun u => (zterm E c u).im with hg
  have hgs : Summable g := hsum.mapL Complex.imCLM
  have hgσ : Summable (fun u => g (σ u)) := (Equiv.summable_iff σ).mpr hgs
  have hsym : ∑' u, g u = ∑' u, g (σ u) := (Equiv.tsum_eq σ g).symm
  have hIm : (logDeriv E.F c).im = ∑' u, g u := by
    rw [hB, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_tsum hsum]
  have hterm : ∀ u : XiZeros E, (g u + g (σ u)) * c.im ≤ 0 := by
    intro u
    have hσv : (σ u).val = (starRingEnd ℂ) u.val := rfl
    have hm : xiDivisor E (σ u).val = xiDivisor E u.val := by
      rw [hσv]; exact divisor_conj hreal u
    set m : ℝ := (xiDivisor E u.val : ℝ) with hmdef
    have hm0 : 0 ≤ m := (xiDivisor_nonneg (E := E)) u.val
    have hcu : c ≠ u.val := fun h => hFc (h ▸ u.property)
    have hcu' : c ≠ (starRingEnd ℂ) u.val := by
      intro h
      apply hFc
      rw [h]
      exact F_zero_conj hreal u.property
    have hm' : xiDivisor E ((starRingEnd ℂ) u.val) = xiDivisor E u.val := divisor_conj hreal u
    have hmC : ((xiDivisor E u.val : ℤ) : ℂ) = ((m : ℝ) : ℂ) := by rw [hmdef]; push_cast; rfl
    have h1 : (1 / (starRingEnd ℂ) u.val) = (starRingEnd ℂ) (1 / u.val) := by
      rw [map_div₀, map_one]
    have e1 : g u = m * ((1 / (c - u.val)).im + (1 / u.val).im) := by
      show (zterm E c u).im = _
      unfold zterm
      rw [hmC, Complex.im_ofReal_mul, Complex.add_im]
    have e2 : g (σ u) = m * ((1 / (c - (starRingEnd ℂ) u.val)).im - (1 / u.val).im) := by
      show (zterm E c (σ u)).im = _
      unfold zterm
      rw [hσv, hm', hmC, Complex.im_ofReal_mul, Complex.add_im, h1, Complex.conj_im]
      ring
    have hgu : g u + g (σ u) = m * ((1 / (c - u.val)).im + (1 / (c - (starRingEnd ℂ) u.val)).im) := by
      rw [e1, e2]; ring
    rw [hgu, mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hm0
      (pair_im_mul_nonpos c u.val hcu hcu' (le_of_lt (hout u.val u.property)))
  have htot : (∑' u, (g u + g (σ u))) * c.im ≤ 0 := by
    rw [← tsum_mul_right]
    exact tsum_nonpos hterm
  rw [hgs.tsum_add hgσ, ← hsym] at htot
  rw [hIm]
  nlinarith [htot]

/-- **Ki–Kim–Lee, Corollary to Theorem 2.5** (the chain step). If `z₁` is a non-real zero of
`(z − a)F − 2μF'` (`μ > 0`, `a` real), then `F` has a zero `z₀` in the upper half-plane whose Jensen disk
contains `z₁`: `(Re z₁ − Re z₀)² + (Im z₁)² ≤ (Im z₀)²`. -/
theorem exists_zero_jensen_disk (a μ : ℝ) (hμ : 0 < μ) {z₁ : ℂ} (hz : z₁.im ≠ 0)
    (h0 : ((z₁ - a) * E.F z₁ - 2 * μ * deriv E.F z₁) = 0) :
    ∃ z₀ : ℂ, E.F z₀ = 0 ∧ 0 < z₀.im ∧ (z₁.re - z₀.re) ^ 2 + z₁.im ^ 2 ≤ z₀.im ^ 2 := by
  by_cases hF : E.F z₁ = 0
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · refine ⟨(starRingEnd ℂ) z₁, F_zero_conj hreal hF, by simp; linarith, ?_⟩
      simp
    · exact ⟨z₁, hF, hpos, by simp⟩
  · by_contra hno
    push_neg at hno
    have hout : ∀ u : ℂ, E.F u = 0 → u.im ^ 2 < (z₁.re - u.re) ^ 2 + z₁.im ^ 2 := by
      intro u hu
      rcases lt_trichotomy u.im 0 with hneg | hzero | hpos
      · have h := hno ((starRingEnd ℂ) u) (F_zero_conj hreal hu) (by simp; linarith)
        simpa using h
      · rw [hzero]
        have : 0 < z₁.im ^ 2 := by positivity
        nlinarith [sq_nonneg (z₁.re - u.re)]
      · exact hno u hu hpos
    have hJ := im_logDeriv_mul_im_nonpos hreal hz hout
    have hμC : (2 : ℂ) * (μ : ℂ) ≠ 0 := by
      have : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
      exact mul_ne_zero two_ne_zero this
    have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hlog : logDeriv E.F z₁ = (((1 / (2 * μ)) : ℝ) : ℂ) * (z₁ - a) := by
      rw [logDeriv_apply, div_eq_iff hF]
      push_cast
      field_simp
      linear_combination -h0
    rw [hlog, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero] at hJ
    have : 0 < 1 / (2 * μ) * z₁.im * z₁.im := by
      have h2 : 0 < 1 / (2 * μ) := by positivity
      have h3 : 0 < z₁.im * z₁.im := mul_self_pos.mpr hz
      nlinarith
    linarith

end Real

end

end RHClose.JensenEntire
