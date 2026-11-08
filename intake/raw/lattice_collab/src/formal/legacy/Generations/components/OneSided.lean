import Mathlib

/-!
# The one-sided swing bridge: bounded backward swings of the compensated phase imply RH

The compensated sieve phase `Φ̃_X = compPhase X` moves forward through every tooth; only its backward
swings are constrained. This file proves that a ONE-SIDED bound on them is enough:

**`riemannHypothesis_of_swingTarget : SwingTarget → RiemannHypothesis`**, where `SwingTarget` says:
on some window `[a, b]` (`0 < a < b`), for every `ε > 0` there is `K` with
`Φ̃_X(t₁) - Φ̃_X(t₂) ≤ K X^ε` for all `a ≤ t₁ ≤ t₂ ≤ b` and all late depths `X`.
The forward motion (the teeth, which grow like `log X` at each zero) is unrestricted. The program's
measured form, `HalfTurnRatchet` (every backward swing `< π`), implies it.

Chain (no explicit formula, no zero-density input):
1. `swing_partial_sum_le` (SwingBook): a backward-swing bound gives `Σ_{n ≤ x} b_n ≤ K' x^ε` for
   `b_n = ã_n (sin t₂ log n - sin t₁ log n)`, `ã_n = (Λ(n) - 1) n^{-1/2} / log n`.
2. `A(x) = K' x^ε - Σ_{n ≤ x} b_n ≥ 0`, and `mellinOne A z = K'/(z - ε) - L(b, z)/z`.
3. `L(b, ·)′ = -(1/2i)·[L(Λ-1) at the four shifts 1/2 ∓ i t₂, 1/2 ∓ i t₁]`, so the Wronskian of
   `P = ζ̂(·-it₂)ζ̂(·+it₁)` and `Q = ζ̂(·+it₂)ζ̂(·-it₁)` is `(2i D′ - S) P Q` (Propagation).
4. **Landau** (`landau_mellin`): if `P, Q` do not vanish on the real segment `(ε, 1]`, the Mellin
   integral converges for every `Re z > ε` (`swing_integrable`); otherwise the continuation near the
   abscissa, built from a primitive on a disc, would contradict Landau.
5. Then `P(z₀) = 0 ⇒ Q(z₀) = 0` on `Re z > ε` (`swing_propagates`).
6. An off-line zero `ρ` forces zeros at `ρ + 2it₂` or `ρ + i(t₂ - t₁)` for infinitely many `t₂`; they
   pile up in a compact set, which `ζ̂` forbids (`zetaReg_zeros_finite`).
-/

open Complex Filter Topology Set MeasureTheory Asymptotics

namespace Generations

/-! ### The swing coefficients as an L-series -/

/-- The swing coefficients, as complex numbers. -/
noncomputable def swingC (t₁ t₂ : ℝ) (n : ℕ) : ℂ := (swingCoeff t₁ t₂ n : ℂ)

lemma abs_atil_le (n : ℕ) : |atil n| ≤ 3 := by
  rw [atil_eq]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos hn1
  have hL2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hΛ0 : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have hΛL : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hpow0 : (0 : ℝ) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hpow1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1.le (by norm_num)
  have hq : |((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / Real.log n| ≤ 3 := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    have : |(ArithmeticFunction.vonMangoldt n : ℝ) - 1| ≤ Real.log n + 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  rw [abs_mul, abs_of_pos hpow0]
  nlinarith [abs_nonneg (((ArithmeticFunction.vonMangoldt n : ℝ) - 1) / Real.log n)]

lemma abs_swingCoeff_le (t₁ t₂ : ℝ) (n : ℕ) : |swingCoeff t₁ t₂ n| ≤ 6 := by
  unfold swingCoeff
  rw [abs_mul]
  have h1 := abs_atil_le n
  have h2 : |Real.sin (t₂ * Real.log n) - Real.sin (t₁ * Real.log n)| ≤ 2 := by
    rw [abs_le]; constructor <;>
      linarith [Real.sin_le_one (t₂ * Real.log n), Real.neg_one_le_sin (t₂ * Real.log n),
        Real.sin_le_one (t₁ * Real.log n), Real.neg_one_le_sin (t₁ * Real.log n)]
  nlinarith [abs_nonneg (atil n), abs_nonneg (Real.sin (t₂ * Real.log n) - Real.sin (t₁ * Real.log n))]

lemma norm_swingC_le (t₁ t₂ : ℝ) (n : ℕ) : ‖swingC t₁ t₂ n‖ ≤ 6 := by
  unfold swingC; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_swingCoeff_le t₁ t₂ n

lemma LSeriesSummable_swingC (t₁ t₂ : ℝ) {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (swingC t₁ t₂) z :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1) hz ⟨6, fun n _ => by simpa using norm_swingC_le t₁ t₂ n⟩

lemma abscissa_swingC_le (t₁ t₂ : ℝ) : LSeries.abscissaOfAbsConv (swingC t₁ t₂) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨6, fun n _ => norm_swingC_le t₁ t₂ n⟩

/-- `e^{ix} - e^{-ix} = 2i sin x` for real `x`. -/
lemma exp_sub_exp_neg_real (x : ℝ) :
    Complex.exp ((x : ℂ) * I) - Complex.exp (((-x : ℝ) : ℂ) * I) = 2 * I * (Real.sin x : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- **`log n · b_n` is the alternating combination of the four twists of `Λ - 1`.** -/
lemma logMul_swingC (t₁ t₂ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.logMul (swingC t₁ t₂) n = (1 / (2 * I)) *
      (twist (vonM - 1) (1 / 2 + ((-t₂ : ℝ) : ℂ) * I) n - twist (vonM - 1) (1 / 2 + (t₂ : ℂ) * I) n -
        twist (vonM - 1) (1 / 2 + ((-t₁ : ℝ) : ℂ) * I) n + twist (vonM - 1) (1 / 2 + (t₁ : ℂ) * I) n) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  unfold twist
  rw [natCast_cpow_critical hn0, natCast_cpow_critical hn0, natCast_cpow_critical hn0,
    natCast_cpow_critical hn0]
  set L := Real.log n with hLdef
  set w : ℂ := (((√(n : ℝ))⁻¹ : ℝ) : ℂ)
  have hcomb : ∀ u : ℝ, Complex.exp (((-(L * -u)) : ℝ) * I) - Complex.exp (((-(L * u)) : ℝ) * I) =
      2 * I * (Real.sin (u * L) : ℂ) := by
    intro u
    have := exp_sub_exp_neg_real (u * L)
    rw [show (-(L * -u)) = u * L by ring, show -(L * u) = -(u * L) by ring]
    exact this
  have hvon : (vonM - 1) n = ((ArithmeticFunction.vonMangoldt n : ℝ) - 1 : ℝ) := by
    simp [vonM]
  have hI : (2 * I) ≠ 0 := by simp
  have hrhs : (1 / (2 * I)) *
      ((vonM - 1) n * (w * Complex.exp (((-(L * -t₂)) : ℝ) * I)) -
        (vonM - 1) n * (w * Complex.exp (((-(L * t₂)) : ℝ) * I)) -
        (vonM - 1) n * (w * Complex.exp (((-(L * -t₁)) : ℝ) * I)) +
        (vonM - 1) n * (w * Complex.exp (((-(L * t₁)) : ℝ) * I))) =
      (vonM - 1) n * w * ((Real.sin (t₂ * L) : ℂ) - (Real.sin (t₁ * L) : ℂ)) := by
    have e2 := hcomb t₂
    have e1 := hcomb t₁
    have hinv : (1 / (2 * I)) * (2 * I) = 1 := by field_simp
    calc _ = (1 / (2 * I)) * ((vonM - 1) n * w * (Complex.exp (((-(L * -t₂)) : ℝ) * I) -
            Complex.exp (((-(L * t₂)) : ℝ) * I)) - (vonM - 1) n * w *
            (Complex.exp (((-(L * -t₁)) : ℝ) * I) - Complex.exp (((-(L * t₁)) : ℝ) * I))) := by ring
      _ = _ := by
        rw [e2, e1]
        linear_combination ((vonM - 1) n * w * ((Real.sin (t₂ * L) : ℂ) - (Real.sin (t₁ * L) : ℂ))) * hinv
  rw [hrhs]
  -- the left side
  simp only [LSeries.logMul, swingC, swingCoeff, ← Complex.natCast_log]
  rw [hvon, atil_eq]
  have hw : w = (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simp only [w]; rw [sqrt_inv_eq_rpow _ (Nat.cast_nonneg n)]
  rw [hw]
  rcases eq_or_ne L 0 with hL0 | hL0
  · rw [← hLdef, hL0]; simp
  · rw [← hLdef]
    have hLc : ((L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hL0
    push_cast
    field_simp

/-- The swing L-series' log-derivative partner, on `Re z > 1`. -/
lemma LSeries_logMul_swingC (t₁ t₂ : ℝ) {z : ℂ} (hz : 1 < z.re) :
    LSeries (LSeries.logMul (swingC t₁ t₂)) z = (1 / (2 * I)) * swingL t₁ t₂ z := by
  have hs : ∀ c : ℝ, LSeriesSummable (twist (vonM - 1) (1 / 2 + (c : ℂ) * I)) z := by
    intro c
    rw [LSeriesSummable_twist]
    have hre : 1 < (1 / 2 + (c : ℂ) * I + z).re := by simp; linarith
    exact (LSeriesSummable_vonM hre).sub (LSeriesSummable_one' hre)
  rw [LSeries_congr (fun {n} hn => logMul_swingC t₁ t₂ hn)]
  have hfun : (fun n => (1 / (2 * I)) *
      (twist (vonM - 1) (1 / 2 + ((-t₂ : ℝ) : ℂ) * I) n - twist (vonM - 1) (1 / 2 + (t₂ : ℂ) * I) n -
        twist (vonM - 1) (1 / 2 + ((-t₁ : ℝ) : ℂ) * I) n + twist (vonM - 1) (1 / 2 + (t₁ : ℂ) * I) n)) =
      (1 / (2 * I)) • (twist (vonM - 1) (1 / 2 + ((-t₂ : ℝ) : ℂ) * I) -
        twist (vonM - 1) (1 / 2 + (t₂ : ℂ) * I) - twist (vonM - 1) (1 / 2 + ((-t₁ : ℝ) : ℂ) * I) +
        twist (vonM - 1) (1 / 2 + (t₁ : ℂ) * I)) := by
    funext n; simp [Pi.smul_apply, smul_eq_mul]
  rw [hfun, LSeries_smul, LSeries_add (((hs _).sub (hs _)).sub (hs _)) (hs _),
    LSeries_sub ((hs _).sub (hs _)) (hs _), LSeries_sub (hs _) (hs _),
    LSeries_twist, LSeries_twist, LSeries_twist, LSeries_twist]
  unfold swingL
  push_cast
  ring_nf

/-- `D′ = -(1/2i)·swingL` on `Re z > 1`. -/
lemma deriv_LSeries_swingC (t₁ t₂ : ℝ) {z : ℂ} (hz : 1 < z.re) :
    deriv (LSeries (swingC t₁ t₂)) z = -((1 / (2 * I)) * swingL t₁ t₂ z) := by
  have hab : LSeries.abscissaOfAbsConv (swingC t₁ t₂) < z.re :=
    (abscissa_swingC_le t₁ t₂).trans_lt (by exact_mod_cast hz)
  rw [LSeries_deriv hab, LSeries_logMul_swingC t₁ t₂ hz]

/-! ### The one-sided majorant and its Mellin transform -/

/-- `A(x) = K x^ε - Σ_{n ≤ x} b_n`, nonnegative under a one-sided swing bound. -/
noncomputable def swingA (t₁ t₂ K ε : ℝ) (x : ℝ) : ℝ :=
  K * x ^ ε - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n

lemma measurable_swingA (t₁ t₂ K ε : ℝ) : Measurable (swingA t₁ t₂ K ε) := by
  unfold swingA
  refine (measurable_const.mul (measurable_id.pow_const ε)).sub ?_
  exact (measurable_from_nat (f := fun m => ∑ n ∈ Finset.Icc 1 m, swingCoeff t₁ t₂ n)).comp
    Nat.measurable_floor

lemma swingA_nonneg {t₁ t₂ K ε : ℝ}
    (hB : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K * x ^ ε) :
    ∀ x, 1 < x → 0 ≤ swingA t₁ t₂ K ε x := fun x hx => by
  unfold swingA; linarith [hB x hx.le]

lemma swingA_ofReal (t₁ t₂ K ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (swingA t₁ t₂ K ε x : ℂ) = K * (x : ℂ) ^ (ε : ℂ) - psum (swingC t₁ t₂) x := by
  unfold swingA psum swingC
  push_cast
  rw [Complex.ofReal_cpow hx.le]

lemma norm_psum_swingC_le (t₁ t₂ : ℝ) {x : ℝ} (hx : 0 ≤ x) : ‖psum (swingC t₁ t₂) x‖ ≤ 6 * x := by
  refine (norm_psum_le _ le_rfl).trans ?_
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ‖swingC t₁ t₂ k‖ ≤ ∑ _k ∈ Finset.Icc 1 ⌊x⌋₊, (6 : ℝ) :=
        Finset.sum_le_sum fun k _ => norm_swingC_le t₁ t₂ k
    _ = 6 * ⌊x⌋₊ := by simp; ring
    _ ≤ 6 * x := by nlinarith [Nat.floor_le hx]

lemma psum_swingC_isBigO (t₁ t₂ : ℝ) : psum (swingC t₁ t₂) =O[atTop] fun x => x ^ (1 : ℝ) := by
  refine IsBigO.of_bound 6 ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hx]
  exact norm_psum_swingC_le t₁ t₂ hx

lemma integrableOn_psum_swingC (t₁ t₂ : ℝ) {z : ℂ} (hz : 1 < z.re) :
    IntegrableOn (fun x : ℝ => psum (swingC t₁ t₂) x * (x : ℂ) ^ (-z - 1)) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => 6 * x ^ (-z.re)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 6
  refine hint.mono' ?_ ?_
  · exact ((measurable_psum _).mul (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    have hp := norm_psum_swingC_le t₁ t₂ hx0.le
    have hxp : x ^ (-z.re - 1) * x = x ^ (-z.re) := by
      rw [show -z.re - 1 = -z.re + (-1) by ring, Real.rpow_add hx0, Real.rpow_neg_one]
      field_simp
    calc ‖psum (swingC t₁ t₂) x‖ * x ^ (-z.re - 1) ≤ 6 * x * x ^ (-z.re - 1) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = 6 * x ^ (-z.re) := by rw [← hxp]; ring

/-- **The Mellin transform of the majorant.** -/
theorem mellinOne_swingA {t₁ t₂ K ε : ℝ} {z : ℂ} (hz : 1 < z.re) (hεz : ε < z.re) :
    mellinOne (swingA t₁ t₂ K ε) z = K / (z - ε) - LSeries (swingC t₁ t₂) z / z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; linarith
  have hzε : z - ε ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  unfold mellinOne
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (swingA t₁ t₂ K ε x : ℂ) * (x : ℂ) ^ (-z - 1) =
      K * (x : ℂ) ^ ((ε : ℂ) - z - 1) - psum (swingC t₁ t₂) x * (x : ℂ) ^ (-z - 1) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    rw [swingA_ofReal t₁ t₂ K ε hx0, sub_mul, mul_assoc, ← Complex.cpow_add _ _ hxc]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hre1 : ((ε : ℂ) - z - 1).re < -1 := by simp; linarith
  have h1 : IntegrableOn (fun x : ℝ => (K : ℂ) * (x : ℂ) ^ ((ε : ℂ) - z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre1 one_pos).const_mul _
  rw [integral_sub h1 (integrableOn_psum_swingC t₁ t₂ hz), integral_const_mul,
    integral_Ioi_cpow_of_lt hre1 one_pos]
  have hL := LSeries_eq_mellinCont (swingC t₁ t₂) zero_le_one (psum_swingC_isBigO t₁ t₂) hz
    (LSeriesSummable_swingC t₁ t₂ hz)
  rw [hL, mellinCont]
  have hcongr : (fun x : ℝ => psum (swingC t₁ t₂) x * (x : ℂ) ^ (-(z + 1))) =
      fun x : ℝ => psum (swingC t₁ t₂) x * (x : ℂ) ^ (-z - 1) := by
    funext x; ring_nf
  rw [hcongr]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have hε1 : (ε : ℂ) - z - 1 + 1 = ε - z := by ring
  rw [hε1]
  field_simp
  have : (ε : ℂ) - z = -(z - ε) := by ring
  rw [this]
  field_simp

/-! ### The continuation and the Wronskian on a half-plane of convergence -/

/-- `D̂(z) = z (K/(z - ε) - mellinOne A z)`: the swing L-series, continued as far as `A` integrates. -/
noncomputable def swingD (t₁ t₂ K ε : ℝ) (z : ℂ) : ℂ :=
  z * (K / (z - ε) - mellinOne (swingA t₁ t₂ K ε) z)

lemma isOpen_re_gt (c : ℝ) : IsOpen {z : ℂ | c < z.re} := isOpen_lt continuous_const continuous_re

theorem wronskian_halfplane {t₁ t₂ K ε c₀ : ℝ} (hc₀ : ε ≤ c₀)
    (hB : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K * x ^ ε)
    (hint : ∀ σ : ℝ, c₀ < σ →
      IntegrableOn (fun x : ℝ => swingA t₁ t₂ K ε x * x ^ (-σ - 1)) (Ioi 1)) :
    DifferentiableOn ℂ (swingD t₁ t₂ K ε) {z : ℂ | c₀ < z.re} ∧
      ∀ z : ℂ, c₀ < z.re →
        deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z - swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z =
          (2 * I * deriv (swingD t₁ t₂ K ε) z - swingS t₁ t₂ z) * swingP t₁ t₂ z * swingQ t₁ t₂ z := by
  set U : Set ℂ := {z : ℂ | c₀ < z.re} with hU
  have hUo : IsOpen U := isOpen_re_gt c₀
  have hM : DifferentiableOn ℂ (mellinOne (swingA t₁ t₂ K ε)) U :=
    differentiableOn_mellinOne (measurable_swingA t₁ t₂ K ε) (swingA_nonneg hB) hint
  have hD : DifferentiableOn ℂ (swingD t₁ t₂ K ε) U := by
    intro z hz
    have hzε : z - ε ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; simp [hU] at hz; linarith
    have hd : DifferentiableAt ℂ (fun y : ℂ => y - (ε : ℂ)) z := differentiableAt_id.sub_const _
    have h1 : DifferentiableWithinAt ℂ (fun z : ℂ => (K : ℂ) / (z - ε)) U z :=
      ((differentiableAt_const (K : ℂ)).div hd hzε).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℂ
        (fun z : ℂ => (K : ℂ) / (z - ε) - mellinOne (swingA t₁ t₂ K ε) z) U z := h1.sub (hM z hz)
    exact differentiableWithinAt_id.mul h2
  refine ⟨hD, ?_⟩
  -- agreement with the L-series on `Re z > max c₀ 1`
  set c₁ : ℝ := max c₀ 1 with hc₁
  have hDL : ∀ z : ℂ, c₁ < z.re → swingD t₁ t₂ K ε z = LSeries (swingC t₁ t₂) z := by
    intro z hz
    have hz1 : 1 < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have hzε : ε < z.re := lt_of_le_of_lt (hc₀.trans (le_max_left _ _)) hz
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1; linarith
    unfold swingD
    rw [mellinOne_swingA hz1 hzε]
    field_simp
    ring
  have hderiv : ∀ z : ℂ, c₁ < z.re →
      deriv (swingD t₁ t₂ K ε) z = -((1 / (2 * I)) * swingL t₁ t₂ z) := by
    intro z hz
    have hz1 : 1 < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have hev : swingD t₁ t₂ K ε =ᶠ[𝓝 z] LSeries (swingC t₁ t₂) := by
      filter_upwards [(isOpen_re_gt c₁).mem_nhds hz] with w hw using hDL w hw
    rw [hev.deriv_eq, deriv_LSeries_swingC t₁ t₂ hz1]
  -- the identity on the smaller half-plane
  have hW1 : ∀ z : ℂ, c₁ < z.re →
      deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z - swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z =
        (2 * I * deriv (swingD t₁ t₂ K ε) z - swingS t₁ t₂ z) * swingP t₁ t₂ z * swingQ t₁ t₂ z := by
    intro z hz
    have hz12 : 1 / 2 < z.re := by linarith [le_max_right c₀ 1]
    rw [wronskian_swing t₁ t₂ hz12, hderiv z hz]
    have hI : (2 * I) ≠ 0 := by simp
    field_simp
    ring
  -- extend by the identity theorem
  have hPan : AnalyticOnNhd ℂ (swingP t₁ t₂) univ :=
    (differentiable_swingP t₁ t₂).differentiableOn.analyticOnNhd isOpen_univ
  have hQan : AnalyticOnNhd ℂ (swingQ t₁ t₂) univ :=
    (differentiable_swingQ t₁ t₂).differentiableOn.analyticOnNhd isOpen_univ
  have hSan : AnalyticOnNhd ℂ (swingS t₁ t₂) univ :=
    (differentiable_swingS t₁ t₂).differentiableOn.analyticOnNhd isOpen_univ
  have hDan : AnalyticOnNhd ℂ (swingD t₁ t₂ K ε) U := hD.analyticOnNhd hUo
  have hF1 : AnalyticOnNhd ℂ (fun z => deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z -
      swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z) U := fun z _ =>
    (((hPan z trivial).deriv.mul (hQan z trivial)).sub ((hPan z trivial).mul (hQan z trivial).deriv))
  have hF2 : AnalyticOnNhd ℂ (fun z => (2 * I * deriv (swingD t₁ t₂ K ε) z - swingS t₁ t₂ z) *
      swingP t₁ t₂ z * swingQ t₁ t₂ z) U := fun z hz =>
    (((analyticAt_const.mul (hDan z hz).deriv).sub (hSan z trivial)).mul (hPan z trivial)).mul
      (hQan z trivial)
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt c₀).isPreconnected
  set z₁ : ℂ := ((c₁ + 1 : ℝ) : ℂ)
  have hz₁ : c₁ < z₁.re := by simp [z₁]
  have hz₁U : z₁ ∈ U := by
    show c₀ < z₁.re; exact lt_of_le_of_lt (le_max_left _ _) hz₁
  have hev : (fun z => deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z -
      swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z) =ᶠ[𝓝 z₁]
      fun z => (2 * I * deriv (swingD t₁ t₂ K ε) z - swingS t₁ t₂ z) *
        swingP t₁ t₂ z * swingQ t₁ t₂ z := by
    filter_upwards [(isOpen_re_gt c₁).mem_nhds hz₁] with z hz using hW1 z hz
  intro z hz
  exact hF1.eqOn_of_preconnected_of_eventuallyEq hF2 hUc hz₁U hev hz

/-! ### Landau: a one-sided bound and good real heights give convergence on `Re z > ε` -/

lemma swingA_integrable_mono {t₁ t₂ K ε : ℝ}
    (hB : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K * x ^ ε)
    {σ σ' : ℝ} (hσ : IntegrableOn (fun x : ℝ => swingA t₁ t₂ K ε x * x ^ (-σ - 1)) (Ioi 1))
    (hle : σ ≤ σ') : IntegrableOn (fun x : ℝ => swingA t₁ t₂ K ε x * x ^ (-σ' - 1)) (Ioi 1) := by
  refine hσ.mono' ?_ ?_
  · exact ((measurable_swingA t₁ t₂ K ε).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    have hA := swingA_nonneg hB x hx1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (by positivity))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) hA

lemma swingA_integrable_of_one_lt {t₁ t₂ K ε : ℝ} {σ : ℝ} (hσ : 1 < σ) (hεσ : ε < σ) :
    IntegrableOn (fun x : ℝ => swingA t₁ t₂ K ε x * x ^ (-σ - 1)) (Ioi 1) := by
  have hb : IntegrableOn (fun x : ℝ => |K| * x ^ (ε - σ - 1) + 6 * x ^ (-σ)) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _).add
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)
  refine hb.mono' ?_ ?_
  · exact ((measurable_swingA t₁ t₂ K ε).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx1
    have hsum : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n| ≤ 6 * x := by
      have := norm_psum_swingC_le t₁ t₂ hx0.le
      unfold psum swingC at this
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    have hA : |swingA t₁ t₂ K ε x| ≤ |K| * x ^ ε + 6 * x := by
      unfold swingA
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 ε)]
      linarith
    have hpow1 : x ^ ε * x ^ (-σ - 1) = x ^ (ε - σ - 1) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hpow2 : x * x ^ (-σ - 1) = x ^ (-σ) := by
      rw [show -σ - 1 = -σ + (-1) by ring, Real.rpow_add hx0, Real.rpow_neg_one]; field_simp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc |swingA t₁ t₂ K ε x| * x ^ (-σ - 1) ≤ (|K| * x ^ ε + 6 * x) * x ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = |K| * x ^ (ε - σ - 1) + 6 * x ^ (-σ) := by rw [← hpow1, ← hpow2]; ring

/-- **Landau step.** Under the one-sided bound, if `P, Q` have no zeros on the real segment
`(ε, 1]`, the Mellin integral of the majorant converges on all of `Re z > ε`. -/
theorem swing_integrable {t₁ t₂ K ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K * x ^ ε)
    (hgood : ∀ σ : ℝ, ε < σ → σ ≤ 1 → swingP t₁ t₂ σ ≠ 0 ∧ swingQ t₁ t₂ σ ≠ 0) :
    ∀ σ : ℝ, ε < σ → IntegrableOn (fun x : ℝ => swingA t₁ t₂ K ε x * x ^ (-σ - 1)) (Ioi 1) := by
  set A := swingA t₁ t₂ K ε with hAdef
  set S : Set ℝ := {σ | IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1)} with hSdef
  by_contra hcon
  push_neg at hcon
  obtain ⟨σ₂, hσ₂, hσ₂S⟩ := hcon
  have hσ₂1 : σ₂ ≤ 1 := by
    by_contra h1; push_neg at h1
    exact hσ₂S (swingA_integrable_of_one_lt h1 hσ₂)
  have hbelow : ∀ σ ∈ S, σ₂ < σ := by
    intro σ hσ
    by_contra hle; push_neg at hle
    exact hσ₂S (swingA_integrable_mono hB hσ hle)
  have hbdd : BddBelow S := ⟨σ₂, fun σ hσ => (hbelow σ hσ).le⟩
  have hmem : ∀ σ : ℝ, 1 < σ → σ ∈ S := fun σ hσ =>
    swingA_integrable_of_one_lt hσ (by linarith)
  have hSne : S.Nonempty := ⟨2, hmem 2 (by norm_num)⟩
  set c := sInf S with hcdef
  have hcσ₂ : σ₂ ≤ c := le_csInf hSne (fun σ hσ => (hbelow σ hσ).le)
  have hc1 : c ≤ 1 := le_of_forall_pos_le_add fun δ hδ => csInf_le hbdd (hmem _ (by linarith))
  have hεc : ε < c := lt_of_lt_of_le hσ₂ hcσ₂
  have hintc : ∀ σ : ℝ, c < σ → IntegrableOn (fun x : ℝ => A x * x ^ (-σ - 1)) (Ioi 1) := by
    intro σ hσ
    obtain ⟨σ', hσ'S, hσ'σ⟩ := exists_lt_of_csInf_lt hSne hσ
    exact swingA_integrable_mono hB hσ'S hσ'σ.le
  obtain ⟨hD, hW⟩ := wronskian_halfplane hεc.le hB hintc
  obtain ⟨hPc, hQc⟩ := hgood c hεc hc1
  -- a disc around the abscissa free of zeros of `P Q`
  have hcont : ContinuousAt (fun z => swingP t₁ t₂ z * swingQ t₁ t₂ z) (c : ℂ) :=
    ((differentiable_swingP t₁ t₂).mul (differentiable_swingQ t₁ t₂)).continuous.continuousAt
  have hne : ∀ᶠ z in 𝓝 (c : ℂ), swingP t₁ t₂ z * swingQ t₁ t₂ z ≠ 0 :=
    hcont.eventually_ne (mul_ne_zero hPc hQc)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hne
  set r := min r₀ ((c - ε) / 2) with hr
  have hrpos : 0 < r := lt_min hr₀ (by linarith)
  have hball' : ∀ z ∈ Metric.ball (c : ℂ) r, swingP t₁ t₂ z * swingQ t₁ t₂ z ≠ 0 := fun z hz =>
    hball z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hre_ball : ∀ z ∈ Metric.ball (c : ℂ) r, ε < z.re := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - (c : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h2 : r ≤ (c - ε) / 2 := min_le_right _ _
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
    linarith
  have hdP : Differentiable ℂ (deriv (swingP t₁ t₂)) := fun z =>
    ((differentiable_swingP t₁ t₂).analyticAt z).deriv.differentiableAt
  have hdQ : Differentiable ℂ (deriv (swingQ t₁ t₂)) := fun z =>
    ((differentiable_swingQ t₁ t₂).analyticAt z).deriv.differentiableAt
  set h : ℂ → ℂ := fun z =>
    ((deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z - swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z) /
      (swingP t₁ t₂ z * swingQ t₁ t₂ z) + swingS t₁ t₂ z) / (2 * I) with hhdef
  have hh : DifferentiableOn ℂ h (Metric.ball (c : ℂ) r) := by
    intro z hz
    have hn := hball' z hz
    have h1 : DifferentiableAt ℂ (fun z => deriv (swingP t₁ t₂) z * swingQ t₁ t₂ z -
        swingP t₁ t₂ z * deriv (swingQ t₁ t₂) z) z :=
      ((hdP z).mul (differentiable_swingQ t₁ t₂ z)).sub ((differentiable_swingP t₁ t₂ z).mul (hdQ z))
    have h2 : DifferentiableAt ℂ (fun z => swingP t₁ t₂ z * swingQ t₁ t₂ z) z :=
      (differentiable_swingP t₁ t₂ z).mul (differentiable_swingQ t₁ t₂ z)
    exact (((h1.div h2 hn).add (differentiable_swingS t₁ t₂ z)).div_const (2 * I)).differentiableWithinAt
  obtain ⟨H, hH⟩ := hh.isExactOn_ball
  set U : Set ℂ := Metric.ball (c : ℂ) r ∩ {z : ℂ | c < z.re} with hUdef
  have hUo : IsOpen U := Metric.isOpen_ball.inter (isOpen_re_gt c)
  have hUc : IsPreconnected U :=
    ((convex_ball (c : ℂ) r).inter (convex_halfSpace_re_gt c)).isPreconnected
  have hHD : DifferentiableOn ℂ (fun z => H z - swingD t₁ t₂ K ε z) U := fun z hz =>
    ((hH z hz.1).differentiableAt.differentiableWithinAt).sub ((hD z hz.2).mono inter_subset_right)
  have hderiv0 : U.EqOn (deriv (fun z => H z - swingD t₁ t₂ K ε z)) 0 := by
    intro z hz
    have hDz : DifferentiableAt ℂ (swingD t₁ t₂ K ε) z :=
      hD.differentiableAt ((isOpen_re_gt c).mem_nhds hz.2)
    rw [show (fun z => H z - swingD t₁ t₂ K ε z) = H - swingD t₁ t₂ K ε from rfl,
      ((hH z hz.1).sub hDz.hasDerivAt).deriv]
    have hn := hball' z hz.1
    have hPz : swingP t₁ t₂ z ≠ 0 := left_ne_zero_of_mul hn
    have hQz : swingQ t₁ t₂ z ≠ 0 := right_ne_zero_of_mul hn
    have hw := hW z hz.2
    have hI : (2 * I) ≠ 0 := by simp
    simp only [Pi.zero_apply, hhdef]
    rw [hw]
    field_simp
    ring
  obtain ⟨κ, hκ⟩ := hUo.exists_is_const_of_deriv_eq_zero hUc hHD hderiv0
  set G : ℂ → ℂ := fun z => K / (z - ε) - (H z - κ) / z with hGdef
  have hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) r) := by
    intro z hz
    have hzre := hre_ball z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hzre; simp at hzre; linarith
    have hzε : z - ε ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hd : DifferentiableAt ℂ (fun y : ℂ => y - (ε : ℂ)) z := differentiableAt_id.sub_const _
    have h1 : DifferentiableAt ℂ (fun y : ℂ => (K : ℂ) / (y - ε)) z :=
      (differentiableAt_const (K : ℂ)).div hd hzε
    have h2 : DifferentiableAt ℂ (fun y : ℂ => (H y - κ) / y) z :=
      ((hH z hz).differentiableAt.sub_const κ).div differentiableAt_id hz0
    exact (h1.sub h2).differentiableWithinAt
  have hGeq : ∀ z ∈ Metric.ball (c : ℂ) r, c < z.re → G z = mellinOne A z := by
    intro z hz hzc
    have hzre := hre_ball z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hzre; simp at hzre; linarith
    have hzε : z - ε ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hk := hκ z ⟨hz, hzc⟩
    have hHz : H z - κ = swingD t₁ t₂ K ε z := by linear_combination hk
    simp only [hGdef]
    rw [hHz]
    unfold swingD
    field_simp
    ring
  obtain ⟨σ, hσc, hσS⟩ := landau_mellin (measurable_swingA t₁ t₂ K ε) (swingA_nonneg hB) hrpos
    hintc hG hGeq
  have := csInf_le hbdd hσS
  linarith

/-- **Zero propagation for a good pair.** Under the one-sided bound, with `P, Q` zero-free on the real
segment `(ε, 1]`: every zero of `P` in `Re z > ε` is a zero of `Q`. -/
theorem swing_propagates {t₁ t₂ K ε : ℝ} (hε : 0 < ε)
    (hB : ∀ x : ℝ, 1 ≤ x → ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, swingCoeff t₁ t₂ n ≤ K * x ^ ε)
    (hgood : ∀ σ : ℝ, ε < σ → σ ≤ 1 → swingP t₁ t₂ σ ≠ 0 ∧ swingQ t₁ t₂ σ ≠ 0)
    {z₀ : ℂ} (hz₀ : ε < z₀.re) (hP0 : swingP t₁ t₂ z₀ = 0) : swingQ t₁ t₂ z₀ = 0 := by
  obtain ⟨hD, hW⟩ := wronskian_halfplane le_rfl hB (swing_integrable hε hB hgood)
  have hnhds : {z : ℂ | ε < z.re} ∈ 𝓝 z₀ := (isOpen_re_gt ε).mem_nhds hz₀
  have hDan : AnalyticAt ℂ (swingD t₁ t₂ K ε) z₀ := (hD.analyticOnNhd (isOpen_re_gt ε)) z₀ hz₀
  refine eq_zero_of_wronskian (q := fun z => 2 * I * deriv (swingD t₁ t₂ K ε) z - swingS t₁ t₂ z)
    ((differentiable_swingP t₁ t₂).analyticAt z₀) ((differentiable_swingQ t₁ t₂).analyticAt z₀)
    ?_ ?_ hP0 ?_
  · exact (continuousAt_const.mul hDan.deriv.continuousAt).sub
      (differentiable_swingS t₁ t₂).continuous.continuousAt
  · filter_upwards [hnhds] with z hz using hW z hz
  · intro hev
    have han : AnalyticOnNhd ℂ (swingP t₁ t₂) univ :=
      (differentiable_swingP t₁ t₂).differentiableOn.analyticOnNhd isOpen_univ
    have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (mem_univ z₀) hev (mem_univ (2 : ℂ))
    simp only [Pi.zero_apply, swingP] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact zetaReg_ne_zero_of_one_le_re (by simp; norm_num) h
    · exact zetaReg_ne_zero_of_one_le_re (by simp; norm_num) h

/-! ### The targets and the bridge -/

/-- **The swing target.** On some window `[a, b]` (`0 < a < b`), for every `ε > 0`, every backward
swing of the compensated phase is at most `K X^ε` at all late depths. Forward motion is free. -/
def SwingTarget : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
    ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → compPhase X t₁ - compPhase X t₂ ≤ K * (X : ℝ) ^ ε

/-- **The half-turn ratchet** (the measured form): on some window, at all late depths, every
backward swing of the compensated phase is less than a half-turn `π`. -/
def HalfTurnRatchet : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ᶠ X : ℕ in atTop,
    ∀ t₁ t₂ : ℝ, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → compPhase X t₁ - compPhase X t₂ < Real.pi

theorem swingTarget_of_halfTurnRatchet (h : HalfTurnRatchet) : SwingTarget := by
  obtain ⟨a, b, ha, hab, hX⟩ := h
  refine ⟨a, b, ha, hab, fun ε hε => ⟨Real.pi, ?_⟩⟩
  filter_upwards [hX, eventually_ge_atTop 1] with X hX hX1 t₁ t₂ h1 h12 h2
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hpow : 1 ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX1' hε.le
  nlinarith [hX t₁ t₂ h1 h12 h2, Real.pi_pos]

lemma norm_add_mul_I_le (w : ℂ) (x : ℝ) : ‖w + (x : ℂ) * I‖ ≤ ‖w‖ + |x| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **THE ONE-SIDED BRIDGE: bounded backward swings of the compensated phase imply the Riemann
hypothesis** (Mathlib's `RiemannHypothesis`). -/
theorem riemannHypothesis_of_swingTarget (h : SwingTarget) : RiemannHypothesis := by
  obtain ⟨a, b, ha, hab, hT⟩ := h
  intro ρ hρ htriv h1
  by_contra hre
  obtain ⟨ρ', hz', h1', hgt⟩ := exists_zero_re_gt hρ htriv h1 hre
  have hlt := re_lt_one_of_zero hz'
  have hzR : zetaReg ρ' = 0 := by rw [zetaReg_of_ne h1', hz', mul_zero]
  set ε : ℝ := (ρ'.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨K, hK⟩ := hT ε hε
  -- heights carrying a zero right of `1/2 + ε`: finitely many
  set Bad : Set ℝ := {t | t ∈ Icc a b ∧ ∃ σ : ℝ, ε < σ ∧ σ ≤ 1 ∧
      (zetaReg (1 / 2 + σ + t * I) = 0 ∨ zetaReg (1 / 2 + σ - t * I) = 0)} with hBad
  have hBadfin : Bad.Finite := by
    by_contra hinf
    have hch : ∀ t ∈ Bad, ∃ z : ℂ, zetaReg z = 0 ∧ |z.im| = t ∧ ‖z‖ ≤ 2 + b := by
      rintro t ⟨⟨hat, htb⟩, σ, hεσ, hσ1, hz | hz⟩
      · have htpos : (0 : ℝ) < t := by linarith
        have hσpos : (0 : ℝ) < 1 / 2 + σ := by linarith
        refine ⟨1 / 2 + σ + t * I, hz, ?_, ?_⟩
        · simp [abs_of_pos htpos]
        · have := norm_add_mul_I_le ((1 / 2 + σ : ℝ) : ℂ) t
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos, abs_of_pos htpos] at this
          push_cast at this
          linarith
      · have htpos : (0 : ℝ) < t := by linarith
        have hσpos : (0 : ℝ) < 1 / 2 + σ := by linarith
        refine ⟨1 / 2 + σ - t * I, hz, ?_, ?_⟩
        · simp [abs_of_pos htpos]
        · have := norm_add_mul_I_le ((1 / 2 + σ : ℝ) : ℂ) (-t)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσpos, abs_neg,
            abs_of_pos htpos] at this
          push_cast at this
          have e : (1 / 2 + σ - t * I : ℂ) = 1 / 2 + σ + -(t : ℂ) * I := by ring
          rw [e]
          linarith
    choose! f hf using hch
    refine not_infinite_zetaReg_zeros hinf (f := f) ?_ (isCompact_closedBall (0 : ℂ) (2 + b)) ?_
      (fun t ht => (hf t ht).1)
    · intro t ht t' ht' heq
      have e1 := (hf t ht).2.1
      have e2 := (hf t' ht').2.1
      rw [heq] at e1
      exact e1.symm.trans e2
    · intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hf t ht).2.2
  -- a good base height and infinitely many good partners
  have hI1 : (Icc a ((a + b) / 2)).Infinite := Icc_infinite (by linarith)
  obtain ⟨t₁, ht₁, ht₁B⟩ := (hI1.diff hBadfin).nonempty
  have hat₁ : a ≤ t₁ := ht₁.1
  have ht₁b : t₁ < b := by linarith [ht₁.2]
  set T : Set ℝ := Ioc t₁ b \ Bad with hTdef
  have hTinf : T.Infinite := (Ioc_infinite ht₁b).diff hBadfin
  have hgood_of : ∀ t ∈ Icc a b, t ∉ Bad → ∀ σ : ℝ, ε < σ → σ ≤ 1 →
      zetaReg (1 / 2 + σ + t * I) ≠ 0 ∧ zetaReg (1 / 2 + σ - t * I) ≠ 0 := by
    intro t ht htB σ hεσ hσ1
    constructor
    · intro hz; exact htB ⟨ht, σ, hεσ, hσ1, Or.inl hz⟩
    · intro hz; exact htB ⟨ht, σ, hεσ, hσ1, Or.inr hz⟩
  have ht₁ab : t₁ ∈ Icc a b := ⟨hat₁, ht₁b.le⟩
  have hdisj : ∀ t₂ ∈ T, zetaReg (ρ' + ((2 * t₂ : ℝ) : ℂ) * I) = 0 ∨
      zetaReg (ρ' + ((t₂ - t₁ : ℝ) : ℂ) * I) = 0 := by
    rintro t₂ ⟨⟨ht₁₂, ht₂b⟩, ht₂B⟩
    have ht₂ab : t₂ ∈ Icc a b := ⟨by linarith, ht₂b⟩
    have hev : ∀ᶠ X : ℕ in atTop, compPhase X t₁ - compPhase X t₂ ≤ K * (X : ℝ) ^ ε :=
      hK.mono fun X hX => hX t₁ t₂ hat₁ ht₁₂.le ht₂b
    obtain ⟨K', hK'⟩ := swing_partial_sum_le hε hev
    have hgood : ∀ σ : ℝ, ε < σ → σ ≤ 1 → swingP t₁ t₂ σ ≠ 0 ∧ swingQ t₁ t₂ σ ≠ 0 := by
      intro σ hεσ hσ1
      obtain ⟨g1p, g1m⟩ := hgood_of t₁ ht₁ab ht₁B σ hεσ hσ1
      obtain ⟨g2p, g2m⟩ := hgood_of t₂ ht₂ab ht₂B σ hεσ hσ1
      unfold swingP swingQ
      refine ⟨mul_ne_zero ?_ ?_, mul_ne_zero ?_ ?_⟩
      · convert g2m using 2; ring
      · convert g1p using 2; ring
      · convert g2p using 2; ring
      · convert g1m using 2; ring
    set z₀ : ℂ := ρ' - 1 / 2 + (t₂ : ℂ) * I with hz₀def
    have hz₀re : ε < z₀.re := by
      have : z₀.re = ρ'.re - 1 / 2 := by simp [hz₀def]
      rw [this, hεdef]; linarith
    have hP0 : swingP t₁ t₂ z₀ = 0 := by
      unfold swingP
      rw [show 1 / 2 - (t₂ : ℂ) * I + z₀ = ρ' by rw [hz₀def]; ring, hzR, zero_mul]
    have hQ0 := swing_propagates hε hK' hgood hz₀re hP0
    unfold swingQ at hQ0
    rcases mul_eq_zero.mp hQ0 with h | h
    · left; convert h using 2; rw [hz₀def]; push_cast; ring
    · right; convert h using 2; rw [hz₀def]; push_cast; ring
  set T1 : Set ℝ := {t | t ∈ T ∧ zetaReg (ρ' + ((2 * t : ℝ) : ℂ) * I) = 0}
  set T2 : Set ℝ := {t | t ∈ T ∧ zetaReg (ρ' + ((t - t₁ : ℝ) : ℂ) * I) = 0}
  have hT12 : T ⊆ T1 ∪ T2 := by
    intro t ht
    rcases hdisj t ht with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hTpos : ∀ t ∈ T, t₁ < t ∧ t ≤ b := fun t ht => ht.1
  rcases Set.infinite_union.mp (hTinf.mono hT12) with h | h
  · refine not_infinite_zetaReg_zeros h (f := fun t => ρ' + ((2 * t : ℝ) : ℂ) * I) ?_
      (isCompact_closedBall (0 : ℂ) (‖ρ'‖ + 2 * b)) ?_ (fun t ht => ht.2)
    · intro t _ t' _ heq
      have := congrArg Complex.im heq
      simp at this; linarith
    · intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h1t, h2t⟩ := hTpos t ht.1
      refine (norm_add_mul_I_le ρ' (2 * t)).trans ?_
      rw [abs_of_pos (by linarith)]; linarith
  · refine not_infinite_zetaReg_zeros h (f := fun t => ρ' + ((t - t₁ : ℝ) : ℂ) * I) ?_
      (isCompact_closedBall (0 : ℂ) (‖ρ'‖ + b)) ?_ (fun t ht => ht.2)
    · intro t _ t' _ heq
      have := congrArg Complex.im heq
      simp at this; linarith
    · intro t ht
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨h1t, h2t⟩ := hTpos t ht.1
      refine (norm_add_mul_I_le ρ' (t - t₁)).trans ?_
      rw [abs_of_pos (by linarith)]; linarith

end Generations
