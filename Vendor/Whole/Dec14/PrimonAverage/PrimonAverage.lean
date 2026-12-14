import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec14.HorizonHecke.HorizonHecke
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Plancherel average of the horizon factor: Hartnoll–Yang's primon formula and where it stops

Tom, 2026-12-14: "put it all in the tree".

On the `(q + 1)`-regular tree a Hecke eigenvalue is `λ = 2√q cos θ`, and the angle `θ ∈ [0, π]` follows the
Kesten–McKay law `μ_q` (`RH.HeckeAngleLaw.plancherel`). The horizon factor is `W = 1 − λρ + qρ²` (`witten`): the black
hole's horizon equation of `RH.HorizonHecke`, and with `r = √q ρ` Hartnoll–Yang's one-prime charged-fermion Witten index
`1 − 2r cos θ + r²` (their eqs. (99)–(100), `p = q`). Its average is

  `A(ρ) = ∫₀^π log(1 − λρ + qρ²) dμ_q(θ)`  (`primonAverage`).

* **Inside the Ramanujan radius** (`primonAverage_inside`, `primonAverage_eq_insideForm`): for `qρ² ≤ 1`,
  `A(ρ) = −((q − 1)/2) log(1 − ρ²)`, Hartnoll–Yang's (91) for one prime (`ρ² = p^{−(2s+1)}`). Proof: the pointwise series
  `log W = −2 Σ (√q ρ)ⁿ cos(nθ)/n` (`hasSum_log_witten`, from `Complex.hasSum_taylorSeries_neg_log`), integrated term
  by term under the dominating series `Σ |√q ρ|ⁿ μ_q` (`intervalIntegral.hasSum_integral_of_dominated_convergence`)
  against `plancherel_cos_odd` / `plancherel_cos_even`, and resummed with `Σ ρ^{2m}/m = −log(1 − ρ²)`. On the radius
  itself (`qρ² = 1`, a logarithmic zero of the integrand at `θ = 0`) by continuity: `A` is continuous in `ρ`
  (`continuous_primonAverage`, dominated by the constant of `abs_log_witten_mul_le`).
* **Outside** (`primonAverage_outside`, `primonAverage_eq_outsideForm`): the reflection `ρ ↦ 1/(qρ)`,
  `W(ρ) = qρ² W(1/(qρ))` (`witten_reflect`, `primonAverage_reflect`), gives for `qρ² ≥ 1`
  `A(ρ) = log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²))`. Every radius at once: `primonAverage_eq`.
* **The kink at `ρ₀ = 1/√q`** (`kink_smooth`, `kink_third`): the two closed forms agree at `ρ₀` with their first and
  second derivatives (`√q`, `q(q + 1)/(q − 1)`); their third derivatives are `2(3q + 1)q^{3/2}/(q − 1)²` inside and
  `−2(4q² + q − 1)q^{3/2}/(q − 1)²` outside, a jump of `−8(q + 1)q^{5/2}/(q − 1)²`. Underneath:
  `d/dρ (inside − outside) = (q + 1)(qρ² − 1)²/(ρ(1 − ρ²)(q²ρ² − 1))`, a double zero at `ρ₀`
  (`hasDerivAt_insideForm_sub_outsideForm`).
* **Where the kink sits** (`witten_eq_zero_iff`, `witten_nonneg_of_matter_le_hecke`): in the black hole's variables
  `W = ρ(λ_BH − λ)`; for `ρ > 0` the integrand's zero meets the band only at `ρ = 1/√q` and `cos θ = 1`: the coldest
  black hole (`hecke_min`) touching the top of the matter band (`matter_le_hecke`). There `W = 2(1 − cos θ)`
  (`witten_ramanujan`).
* **The negative it settles** (`ramanujan_lt_one`, `primonAverage_lt_insideForm`, `tendsto_insideForm_one`,
  `primonAverage_one`): the inside formula is not the average at the Hawking–Page radius `ρ = 1`. For `q > 1`,
  `1/√q < 1`; on the whole window `1/√q < ρ < 1` the average is strictly below `−((q − 1)/2) log(1 − ρ²)`; that formula
  goes to `+∞` as `ρ → 1⁻`, while `A(1) = log q − ((q − 1)/2) log(1 − 1/q²)` is finite (`log 2 − ½ log(3/4)` at `q = 2`,
  `primonAverage_one_two`).

The kink is a statement about the two closed forms' iterated derivatives at `ρ₀`. `A` equals the inside form on
`qρ² ≤ 1` and the outside form on `qρ² ≥ 1`, so these are its one-sided derivatives there; a one-sided-derivative
statement for `A` itself is not written.

Sources: Hartnoll–Yang, arXiv:2502.02661 §6.2, eqs. (88)–(91), as read in `new-physics/thesis_final`
`DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md` §A.3 (lines 105–122) and §B2 (lines 245–286); the reader's numerical
checks `blackholes/checks.py` §3a and §3 (lines 57–73) and `checks2.py` (lines 4–10), not in the tree. Mathlib and
rh-lean only.
-/

set_option autoImplicit false

namespace RH.PrimonAverage

open Real RH.HeckeAngleLaw intervalIntegral Filter Topology Set MeasureTheory

/-! ## The horizon factor and its average -/

/-- The horizon factor at the Hecke eigenvalue `λ = 2√q cos θ`: `W = 1 − λρ + qρ²`. -/
noncomputable def witten (q ρ θ : ℝ) : ℝ := 1 - 2 * √q * cos θ * ρ + q * ρ ^ 2

/-- **The Plancherel average of the horizon factor**: `A(ρ) = ∫₀^π log(1 − λρ + qρ²) dμ_q(θ)`. -/
noncomputable def primonAverage (q ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Real.log (witten q ρ θ) * plancherel q θ

/-- Hartnoll–Yang's closed form (91), inside the Ramanujan radius: `−((q − 1)/2) log(1 − ρ²)`. -/
noncomputable def insideForm (q ρ : ℝ) : ℝ := -((q - 1) / 2) * Real.log (1 - ρ ^ 2)

/-- The reflected closed form, outside the Ramanujan radius: `log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²))`. -/
noncomputable def outsideForm (q ρ : ℝ) : ℝ :=
  Real.log (q * ρ ^ 2) - ((q - 1) / 2) * Real.log (1 - 1 / (q ^ 2 * ρ ^ 2))

theorem witten_eq_sq {q : ℝ} (hq : 0 ≤ q) (ρ θ : ℝ) :
    witten q ρ θ = (√q * ρ - cos θ) ^ 2 + sin θ ^ 2 := by
  have hs := sq_sqrt hq
  have hsc := sin_sq_add_cos_sq θ
  unfold witten
  linear_combination (-ρ ^ 2) * hs - hsc

theorem witten_nonneg {q : ℝ} (hq : 0 ≤ q) (ρ θ : ℝ) : 0 ≤ witten q ρ θ := by
  rw [witten_eq_sq hq]; positivity

theorem sin_sq_le_witten {q : ℝ} (hq : 0 ≤ q) (ρ θ : ℝ) : sin θ ^ 2 ≤ witten q ρ θ := by
  rw [witten_eq_sq hq]; nlinarith [sq_nonneg (√q * ρ - cos θ)]

/-- Off the Ramanujan radius the horizon factor never vanishes. -/
theorem witten_pos {q ρ : ℝ} (hq : 0 ≤ q) (h : q * ρ ^ 2 ≠ 1) (θ : ℝ) : 0 < witten q ρ θ := by
  rw [witten_eq_sq hq]
  have hs := sq_sqrt hq
  have hsc := sin_sq_add_cos_sq θ
  by_contra hle
  rw [not_lt] at hle
  have h1 : (√q * ρ - cos θ) ^ 2 = 0 := by nlinarith [sq_nonneg (√q * ρ - cos θ), sq_nonneg (sin θ)]
  have h2 : sin θ ^ 2 = 0 := by nlinarith [sq_nonneg (√q * ρ - cos θ), sq_nonneg (sin θ)]
  have h3 : √q * ρ = cos θ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  apply h
  calc q * ρ ^ 2 = (√q * ρ) ^ 2 := by rw [mul_pow, hs]
    _ = cos θ ^ 2 := by rw [h3]
    _ = 1 := by linarith

/-- **The reflection** `ρ ↦ 1/(qρ)`: `1 − λρ + qρ² = qρ² (1 − λρ' + qρ'²)`, `ρ' = 1/(qρ)`. -/
theorem witten_reflect {q ρ : ℝ} (hq : q ≠ 0) (hρ : ρ ≠ 0) (θ : ℝ) :
    witten q ρ θ = q * ρ ^ 2 * witten q (1 / (q * ρ)) θ := by
  unfold witten; field_simp; ring

/-! ## The pointwise series -/

/-- **The pointwise series**: for `qρ² < 1`, `log(1 − λρ + qρ²) = log|1 − √q ρ e^{iθ}|² = −2 Σ_{n ≥ 1} (√q ρ)ⁿ cos(nθ)/n`;
here as `Σ (√q ρ)ⁿ cos(nθ)/n = −½ log W` (the `n = 0` term is `0`). -/
theorem hasSum_log_witten {q ρ : ℝ} (hq : 0 ≤ q) (h : q * ρ ^ 2 < 1) (θ : ℝ) :
    HasSum (fun n : ℕ => (√q * ρ) ^ n * cos (n * θ) / n) (-Real.log (witten q ρ θ) / 2) := by
  set x := √q * ρ with hx
  have hx2 : x ^ 2 < 1 := by rw [hx, mul_pow, sq_sqrt hq]; exact h
  have hxa : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 hx2
  set z : ℂ := (x : ℂ) * Complex.exp (θ * Complex.I) with hz
  have hzn : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hxa
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hzn)
  convert hs using 1
  · funext n
    have e : z ^ n / (n : ℂ) = ((x ^ n / n : ℝ) : ℂ) * Complex.exp (((n * θ : ℝ)) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  · have hre : (1 - z).re = 1 - x * cos θ := by
      simp [hz, Complex.exp_ofReal_mul_I_re]
    have him : (1 - z).im = -(x * sin θ) := by
      simp [hz, Complex.exp_ofReal_mul_I_im]
    have hn : Complex.normSq (1 - z) = witten q ρ θ := by
      rw [Complex.normSq_apply, hre, him]
      have hsc := sin_sq_add_cos_sq θ
      have hs := sq_sqrt hq
      unfold witten
      rw [hx]
      linear_combination (√q * ρ) ^ 2 * hsc + ρ ^ 2 * hs
    rw [Complex.neg_re, Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _), hn]
    ring

/-! ## The law: continuity and size -/

theorem continuous_plancherel {q : ℝ} (hq : 1 < q) : Continuous (plancherel q) :=
  continuous_law (abs_inv_lt_one hq)

theorem plancherel_nonneg {q : ℝ} (hq : 1 < q) (θ : ℝ) : 0 ≤ plancherel q θ := by
  have hq0 : 0 < q := by linarith
  have hL := letter_pos (abs_inv_lt_one hq) θ
  unfold plancherel law haar
  exact div_nonneg (mul_nonneg (by positivity) (by positivity)) hL.le

theorem abs_cos_div_natCast_le (n : ℕ) (y : ℝ) : |cos y / n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast]
    exact div_le_one_of_le₀ ((abs_cos_le_one y).trans (by exact_mod_cast hn)) (Nat.cast_nonneg n)

/-! ## Inside the Ramanujan radius: Hartnoll–Yang's (91) -/

/-- **Hartnoll–Yang's (91), the averaged horizon factor inside the Ramanujan radius**: for `qρ² < 1`,
`∫₀^π log(1 − λρ + qρ²) dμ_q(θ) = −((q − 1)/2) log(1 − ρ²)`. Term by term: the series of `hasSum_log_witten`, dominated
by `|√q ρ|ⁿ μ_q`, against `plancherel_cos_odd` and `plancherel_cos_even`, then `Σ ρ^{2m}/m = −log(1 − ρ²)`. -/
theorem primonAverage_inside {q ρ : ℝ} (hq : 1 < q) (h : q * ρ ^ 2 < 1) :
    primonAverage q ρ = insideForm q ρ := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  set x := √q * ρ with hx
  have hx2 : x ^ 2 = q * ρ ^ 2 := by rw [hx, mul_pow, sq_sqrt hq0.le]
  have hxa : |x| < 1 := (sq_lt_one_iff_abs_lt_one x).1 (by rw [hx2]; exact h)
  have hρ2 : ρ ^ 2 < 1 := by
    have : ρ ^ 2 ≤ q * ρ ^ 2 := le_mul_of_one_le_left (sq_nonneg ρ) hq.le
    linarith
  have hμc := continuous_plancherel hq
  set F : ℕ → ℝ → ℝ := fun n θ => (x ^ n * cos (n * θ) / n) * plancherel q θ with hF
  set f : ℝ → ℝ := fun θ => (-Real.log (witten q ρ θ) / 2) * plancherel q θ with hf
  have hDCT : HasSum (fun n => ∫ θ in (0:ℝ)..π, F n θ) (∫ θ in (0:ℝ)..π, f θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n θ => |x| ^ n * plancherel q θ) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (Continuous.mul (by fun_prop) hμc).aestronglyMeasurable
    · intro n
      refine ae_of_all _ (fun θ _ => ?_)
      have hc := abs_cos_div_natCast_le n (n * θ)
      have hμ := plancherel_nonneg hq θ
      simp only [hF, Real.norm_eq_abs]
      rw [show x ^ n * cos (n * θ) / n * plancherel q θ = x ^ n * (cos (n * θ) / n) * plancherel q θ by ring,
        abs_mul, abs_mul, abs_pow, abs_of_nonneg hμ]
      have h1 := mul_le_mul_of_nonneg_left hc (pow_nonneg (abs_nonneg x) n)
      have h2 := mul_le_mul_of_nonneg_right h1 hμ
      linarith
    · exact ae_of_all _ (fun θ _ => (summable_geometric_of_lt_one (abs_nonneg x) hxa).mul_right _)
    · have e : (fun θ => ∑' n, |x| ^ n * plancherel q θ) = fun θ => (∑' n, |x| ^ n) * plancherel q θ := by
        funext θ; exact tsum_mul_right
      rw [e]
      exact (continuous_const.mul hμc).intervalIntegrable _ _
    · exact ae_of_all _ (fun θ _ => (hasSum_log_witten hq0.le h θ).mul_right _)
  have hc : ∀ n : ℕ, ∫ θ in (0:ℝ)..π, F n θ = x ^ n / n * ∫ θ in (0:ℝ)..π, cos (n * θ) * plancherel q θ := by
    intro n
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; simp only [hF]; ring
  set S := (q - 1) / 4 * Real.log (1 - ρ ^ 2) with hS
  have hodd : HasSum (fun k : ℕ => ∫ θ in (0:ℝ)..π, F (2 * k + 1) θ) 0 := by
    have h0 : ∀ k : ℕ, ∫ θ in (0:ℝ)..π, F (2 * k + 1) θ = 0 := by
      intro k
      rw [hc]
      have e : (fun θ => cos (((2 * k + 1 : ℕ) : ℝ) * θ) * plancherel q θ) =
          fun θ => cos ((2 * k + 1 : ℝ) * θ) * plancherel q θ := by
        funext θ; push_cast; ring_nf
      rw [e, plancherel_cos_odd q k, mul_zero]
    simp only [h0]; exact hasSum_zero
  have heven : HasSum (fun k : ℕ => ∫ θ in (0:ℝ)..π, F (2 * k) θ) S := by
    have h0 : ∫ θ in (0:ℝ)..π, F (2 * 0) θ = 0 := by rw [hc]; simp
    have hterm : ∀ m : ℕ, ∫ θ in (0:ℝ)..π, F (2 * (m + 1)) θ =
        -((q - 1) / 4) * ((ρ ^ 2) ^ (m + 1) / (m + 1)) := by
      intro m
      rw [hc]
      have e : (fun θ => cos (((2 * (m + 1) : ℕ) : ℝ) * θ) * plancherel q θ) =
          fun θ => cos ((2 * m + 2 : ℝ) * θ) * plancherel q θ := by
        funext θ; push_cast; ring_nf
      rw [e, plancherel_cos_even hq m, pow_mul, hx2, mul_pow]
      push_cast
      field_simp
      ring
    rw [← hasSum_nat_add_iff' (f := fun k : ℕ => ∫ θ in (0:ℝ)..π, F (2 * k) θ) 1]
    simp only [Finset.range_one, Finset.sum_singleton, h0, sub_zero, hterm]
    have hl := (Real.hasSum_pow_div_log_of_abs_lt_one (x := ρ ^ 2)
      (by rw [abs_of_nonneg (sq_nonneg ρ)]; exact hρ2)).mul_left (-((q - 1) / 4))
    have hSv : S = -((q - 1) / 4) * -Real.log (1 - ρ ^ 2) := by rw [hS]; ring
    rw [hSv]
    exact hl
  have hall := HasSum.even_add_odd (f := fun n => ∫ θ in (0:ℝ)..π, F n θ) heven hodd
  rw [add_zero] at hall
  have huniq := hDCT.unique hall
  have hfA : ∫ θ in (0:ℝ)..π, f θ = -(primonAverage q ρ) / 2 := by
    unfold primonAverage
    rw [show -(∫ θ in (0:ℝ)..π, Real.log (witten q ρ θ) * plancherel q θ) / 2 =
      (-1 / 2) * ∫ θ in (0:ℝ)..π, Real.log (witten q ρ θ) * plancherel q θ by ring, ← intervalIntegral.integral_const_mul]
    congr 1; funext θ; simp only [hf]; ring
  rw [hfA, hS] at huniq
  unfold insideForm
  linarith

/-! ## Outside the Ramanujan radius: the reflection -/

theorem continuous_witten (q ρ : ℝ) : Continuous (witten q ρ) := by
  unfold witten; fun_prop

theorem continuous_witten_radius (q θ : ℝ) : Continuous fun ρ => witten q ρ θ := by
  unfold witten; fun_prop

/-- `ρ ↦ 1/(qρ)` exchanges the two sides of the Ramanujan radius: `q (1/(qρ))² = 1/(qρ²)`. -/
theorem reflect_sq {q ρ : ℝ} (hq : q ≠ 0) (hρ : ρ ≠ 0) : q * (1 / (q * ρ)) ^ 2 = 1 / (q * ρ ^ 2) := by
  field_simp

/-- **The averaged reflection**: `A(ρ) = log(qρ²) + A(1/(qρ))` for `ρ ≠ 0` (mass one, `plancherel_mass`). -/
theorem primonAverage_reflect {q ρ : ℝ} (hq : 1 < q) (hρ : ρ ≠ 0) :
    primonAverage q ρ = Real.log (q * ρ ^ 2) + primonAverage q (1 / (q * ρ)) := by
  have hq0 : 0 < q := by linarith
  have hqρ : 0 < q * ρ ^ 2 := by positivity
  by_cases h1 : q * ρ ^ 2 = 1
  · have e : 1 / (q * ρ) = ρ := by
      rw [div_eq_iff (mul_ne_zero hq0.ne' hρ)]
      linear_combination -h1
    rw [e, h1, Real.log_one, zero_add]
  · have h1' : q * (1 / (q * ρ)) ^ 2 ≠ 1 := by
      rw [reflect_sq hq0.ne' hρ]
      intro h
      rw [div_eq_one_iff_eq hqρ.ne'] at h
      exact h1 h.symm
    have hW := fun θ => witten_pos hq0.le h1' θ
    unfold primonAverage
    have e : (fun θ => Real.log (witten q ρ θ) * plancherel q θ) = fun θ =>
        Real.log (q * ρ ^ 2) * plancherel q θ + Real.log (witten q (1 / (q * ρ)) θ) * plancherel q θ := by
      funext θ
      rw [witten_reflect hq0.ne' hρ, Real.log_mul hqρ.ne' (hW θ).ne']
      ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, plancherel_mass hq, mul_one]
    · exact (continuous_const.mul (continuous_plancherel hq)).intervalIntegrable _ _
    · exact (((continuous_witten q _).log (fun θ => (hW θ).ne')).mul
        (continuous_plancherel hq)).intervalIntegrable _ _

/-- **Outside the Ramanujan radius**: for `qρ² > 1`,
`∫₀^π log(1 − λρ + qρ²) dμ_q = log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²))`. -/
theorem primonAverage_outside {q ρ : ℝ} (hq : 1 < q) (h : 1 < q * ρ ^ 2) :
    primonAverage q ρ = outsideForm q ρ := by
  have hq0 : 0 < q := by linarith
  have hρ : ρ ≠ 0 := by rintro rfl; simp at h; linarith
  have hqρ : 0 < q * ρ ^ 2 := by positivity
  have hin : q * (1 / (q * ρ)) ^ 2 < 1 := by
    rw [reflect_sq hq0.ne' hρ]; exact (div_lt_one hqρ).2 h
  rw [primonAverage_reflect hq hρ, primonAverage_inside hq hin]
  unfold insideForm outsideForm
  have e : (1 / (q * ρ)) ^ 2 = 1 / (q ^ 2 * ρ ^ 2) := by rw [div_pow, one_pow, mul_pow]
  rw [e]
  ring

/-- The outside form is the inside form reflected: `outsideForm q ρ = log(qρ²) + insideForm q (1/(qρ))`. -/
theorem outsideForm_eq_reflect {q ρ : ℝ} : outsideForm q ρ = Real.log (q * ρ ^ 2) + insideForm q (1 / (q * ρ)) := by
  unfold insideForm outsideForm
  rw [div_pow, one_pow, mul_pow]
  ring

/-! ## On the Ramanujan radius: continuity -/

/-- The constant in `μ_q(θ) ≤ C_q sin²θ`: `C_q = (2/π)(1 + 1/q)/(1 − 1/q)²`. -/
noncomputable def lawBound (q : ℝ) : ℝ := 2 / π * (1 + q⁻¹) / (1 - q⁻¹) ^ 2

theorem plancherel_le {q : ℝ} (hq : 1 < q) (θ : ℝ) : plancherel q θ ≤ lawBound q * sin θ ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hr : 0 < q⁻¹ := inv_pos.2 hq0
  have hr1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hle : (1 - q⁻¹) ^ 2 ≤ letter q⁻¹ θ := by
    rw [letter_eq]; nlinarith [sq_nonneg (sin θ)]
  have hpos : 0 < (1 - q⁻¹) ^ 2 := pow_pos (sub_pos.2 hr1) 2
  calc plancherel q θ = haar θ * (1 + q⁻¹) / letter q⁻¹ θ := rfl
    _ ≤ haar θ * (1 + q⁻¹) / (1 - q⁻¹) ^ 2 :=
        div_le_div_of_nonneg_left (by unfold haar; positivity) hpos hle
    _ = lawBound q * sin θ ^ 2 := by unfold haar lawBound; ring

/-- **A uniform bound for the integrand**: for `|ρ| ≤ R`,
`|log(1 − λρ + qρ²) μ_q(θ)| ≤ C_q (log((1 + √q R)²) + 1)`, from `sin²θ ≤ W ≤ (1 + √q R)²` and `|s log s| < 1`. -/
theorem abs_log_witten_mul_le {q R ρ θ : ℝ} (hq : 1 < q) (hρ : |ρ| ≤ R) :
    |Real.log (witten q ρ θ) * plancherel q θ| ≤ lawBound q * (Real.log ((1 + √q * R) ^ 2) + 1) := by
  have hq0 : 0 < q := by linarith
  have hR : 0 ≤ R := (abs_nonneg ρ).trans hρ
  have hs0 : 0 ≤ √q := sqrt_nonneg q
  have hsR : 0 ≤ √q * R := mul_nonneg hs0 hR
  have hK : 0 ≤ Real.log ((1 + √q * R) ^ 2) := Real.log_nonneg (by nlinarith)
  have hB : 0 ≤ lawBound q := by
    unfold lawBound
    have : 0 < 1 + q⁻¹ := by positivity
    positivity
  have hμ0 := plancherel_nonneg hq θ
  have hμ := plancherel_le hq θ
  rw [abs_mul, abs_of_nonneg hμ0]
  rcases (sq_nonneg (sin θ)).lt_or_eq with hpos | hzero
  · have hs1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
    have hWs : sin θ ^ 2 ≤ witten q ρ θ := sin_sq_le_witten hq0.le ρ θ
    have hWpos : 0 < witten q ρ θ := lt_of_lt_of_le hpos hWs
    have hWle : witten q ρ θ ≤ (1 + √q * R) ^ 2 := by
      have hc : -(cos θ * ρ) ≤ R := by
        have h1 := neg_le_abs (cos θ * ρ)
        rw [abs_mul] at h1
        have h2 := abs_cos_le_one θ
        nlinarith [abs_nonneg ρ, abs_nonneg (cos θ)]
      have hc2 : -(2 * √q * cos θ * ρ) ≤ 2 * √q * R := by nlinarith
      have hρ2 : ρ ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      have hq2 : q * ρ ^ 2 ≤ (√q * R) ^ 2 := by
        rw [mul_pow, sq_sqrt hq0.le]; exact mul_le_mul_of_nonneg_left hρ2 hq0.le
      unfold witten
      nlinarith
    have hlog1 : Real.log (witten q ρ θ) ≤ Real.log ((1 + √q * R) ^ 2) := Real.log_le_log hWpos hWle
    have hlog2 : Real.log (sin θ ^ 2) ≤ Real.log (witten q ρ θ) := Real.log_le_log hpos hWs
    have hls : Real.log (sin θ ^ 2) ≤ 0 := Real.log_nonpos hpos.le hs1
    have habs : |Real.log (witten q ρ θ)| ≤ Real.log ((1 + √q * R) ^ 2) + -Real.log (sin θ ^ 2) := by
      rw [abs_le]; constructor <;> linarith
    have hsl : -Real.log (sin θ ^ 2) * sin θ ^ 2 ≤ 1 := by
      have := Real.abs_log_mul_self_lt (sin θ ^ 2) hpos hs1
      rw [abs_lt] at this; linarith
    calc |Real.log (witten q ρ θ)| * plancherel q θ
        ≤ (Real.log ((1 + √q * R) ^ 2) + -Real.log (sin θ ^ 2)) * (lawBound q * sin θ ^ 2) :=
          mul_le_mul habs hμ hμ0 (by linarith)
      _ = lawBound q * (Real.log ((1 + √q * R) ^ 2) * sin θ ^ 2 + -Real.log (sin θ ^ 2) * sin θ ^ 2) := by ring
      _ ≤ lawBound q * (Real.log ((1 + √q * R) ^ 2) + 1) := by
          apply mul_le_mul_of_nonneg_left _ hB
          have := mul_le_mul_of_nonneg_left hs1 hK
          linarith
  · have h0 : plancherel q θ = 0 := by
      rw [← hzero, mul_zero] at hμ
      exact le_antisymm hμ hμ0
    rw [h0, mul_zero]
    positivity

/-- **The average is continuous in the radius**, across the Ramanujan radius too: dominated convergence with the
constant bound of `abs_log_witten_mul_le`. -/
theorem continuous_primonAverage {q : ℝ} (hq : 1 < q) : Continuous (primonAverage q) := by
  have hq0 : 0 < q := by linarith
  rw [continuous_iff_continuousAt]
  intro ρ₀
  unfold primonAverage
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => lawBound q * (Real.log ((1 + √q * (|ρ₀| + 1)) ^ 2) + 1)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (fun ρ => ((Real.measurable_log.comp (continuous_witten q ρ).measurable).mul
      (continuous_plancherel hq).measurable).aestronglyMeasurable)
  · have hn : Ioo (ρ₀ - 1) (ρ₀ + 1) ∈ 𝓝 ρ₀ := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hn] with ρ hρ
    refine ae_of_all _ (fun θ _ => ?_)
    rw [Real.norm_eq_abs]
    apply abs_log_witten_mul_le hq
    rw [abs_le]
    constructor
    · linarith [neg_abs_le ρ₀, hρ.1]
    · linarith [le_abs_self ρ₀, hρ.2]
  · exact intervalIntegrable_const
  · refine ae_of_all _ (fun θ _ => ?_)
    by_cases hs : sin θ = 0
    · have h0 : plancherel q θ = 0 := by simp [plancherel, law, haar, hs]
      simp only [h0, mul_zero]
      exact continuousAt_const
    · have hp : 0 < sin θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
      have hW : witten q ρ₀ θ ≠ 0 := (lt_of_lt_of_le hp (sin_sq_le_witten hq0.le ρ₀ θ)).ne'
      exact ((continuous_witten_radius q θ).continuousAt.log hW).mul continuousAt_const

theorem continuousAt_insideForm {q ρ : ℝ} (h : ρ ^ 2 < 1) : ContinuousAt (insideForm q) ρ := by
  unfold insideForm
  exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).log (sub_pos.2 h).ne')

/-- **Hartnoll–Yang's (91) up to and including the Ramanujan radius**: for `qρ² ≤ 1`, `A(ρ) = −((q − 1)/2) log(1 − ρ²)`.
On the radius itself the integrand has a logarithmic zero at `θ = 0`; the value is the limit from inside
(`continuous_primonAverage`). -/
theorem primonAverage_eq_insideForm {q ρ : ℝ} (hq : 1 < q) (h : q * ρ ^ 2 ≤ 1) :
    primonAverage q ρ = insideForm q ρ := by
  rcases h.lt_or_eq with h | h
  · exact primonAverage_inside hq h
  · have hq0 : 0 < q := by linarith
    have hρ2 : ρ ^ 2 < 1 := by
      have e : ρ ^ 2 = 1 / q := by rw [eq_div_iff hq0.ne']; linarith
      rw [e]; exact (div_lt_one hq0).2 hq
    have hg : Tendsto (fun t : ℝ => t * ρ) (𝓝[<] 1) (𝓝 ρ) := by
      have : Tendsto (fun t : ℝ => t * ρ) (𝓝 1) (𝓝 (1 * ρ)) :=
        (continuous_id.mul continuous_const).tendsto 1
      rw [one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun t => primonAverage q (t * ρ)) (𝓝[<] 1) (𝓝 (primonAverage q ρ)) :=
      ((continuous_primonAverage hq).tendsto ρ).comp hg
    have h2 : Tendsto (fun t => insideForm q (t * ρ)) (𝓝[<] 1) (𝓝 (insideForm q ρ)) :=
      (continuousAt_insideForm hρ2).tendsto.comp hg
    have h3 : (fun t => insideForm q (t * ρ)) =ᶠ[𝓝[<] 1] (fun t => primonAverage q (t * ρ)) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
      symm
      apply primonAverage_inside hq
      have e : q * (t * ρ) ^ 2 = t ^ 2 * (q * ρ ^ 2) := by ring
      rw [e, h, mul_one]
      nlinarith [ht.1, ht.2]
    exact tendsto_nhds_unique h1 (h2.congr' h3)

/-- On the Ramanujan radius the two closed forms agree. -/
theorem insideForm_eq_outsideForm {q ρ : ℝ} (hq : 0 < q) (h : q * ρ ^ 2 = 1) :
    insideForm q ρ = outsideForm q ρ := by
  have e1 : ρ ^ 2 = 1 / q := by rw [eq_div_iff hq.ne']; linarith
  have e2 : q ^ 2 * ρ ^ 2 = q := by rw [e1]; field_simp
  unfold insideForm outsideForm
  rw [h, Real.log_one, e2, e1]
  ring

theorem primonAverage_eq_outsideForm {q ρ : ℝ} (hq : 1 < q) (h : 1 ≤ q * ρ ^ 2) :
    primonAverage q ρ = outsideForm q ρ := by
  rcases h.lt_or_eq with h | h
  · exact primonAverage_outside hq h
  · rw [primonAverage_eq_insideForm hq h.ge, insideForm_eq_outsideForm (by linarith) h.symm]

/-- **The Plancherel average of the horizon factor, for every radius**: the inside form up to the Ramanujan radius
`qρ² = 1`, the reflected form beyond it. -/
theorem primonAverage_eq {q : ℝ} (hq : 1 < q) (ρ : ℝ) :
    primonAverage q ρ = if q * ρ ^ 2 ≤ 1 then insideForm q ρ else outsideForm q ρ := by
  split_ifs with h
  · exact primonAverage_eq_insideForm hq h
  · exact primonAverage_eq_outsideForm hq (not_le.1 h).le

/-! ## The kink at the Ramanujan radius -/

/-- The first derivative of the inside form, `(q − 1)ρ/(1 − ρ²)`. -/
noncomputable def inside₁ (q ρ : ℝ) : ℝ := (q - 1) * ρ / (1 - ρ ^ 2)

/-- The second derivative of the inside form, `(q − 1)(1 + ρ²)/(1 − ρ²)²`. -/
noncomputable def inside₂ (q ρ : ℝ) : ℝ := (q - 1) * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 2

/-- The third derivative of the inside form, `2(q − 1)ρ(ρ² + 3)/(1 − ρ²)³`. -/
noncomputable def inside₃ (q ρ : ℝ) : ℝ := 2 * (q - 1) * ρ * (ρ ^ 2 + 3) / (1 - ρ ^ 2) ^ 3

/-- The first derivative of the outside form, `(2q²ρ² − q − 1)/(ρ(q²ρ² − 1))`. -/
noncomputable def outside₁ (q ρ : ℝ) : ℝ := (2 * q ^ 2 * ρ ^ 2 - q - 1) / (ρ * (q ^ 2 * ρ ^ 2 - 1))

/-- The second derivative of the outside form. -/
noncomputable def outside₂ (q ρ : ℝ) : ℝ :=
  -(2 * q ^ 4 * ρ ^ 4 - 3 * q ^ 3 * ρ ^ 2 - q ^ 2 * ρ ^ 2 + q + 1) / (ρ ^ 2 * (q ^ 2 * ρ ^ 2 - 1) ^ 2)

/-- The third derivative of the outside form. -/
noncomputable def outside₃ (q ρ : ℝ) : ℝ :=
  2 * (2 * q ^ 6 * ρ ^ 6 - 6 * q ^ 5 * ρ ^ 4 + 3 * q ^ 3 * ρ ^ 2 + 3 * q ^ 2 * ρ ^ 2 - q - 1) /
    (ρ ^ 3 * (q ^ 2 * ρ ^ 2 - 1) ^ 3)

theorem hasDerivAt_insideForm {q ρ : ℝ} (h : ρ ^ 2 < 1) : HasDerivAt (insideForm q) (inside₁ q ρ) ρ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 h).ne'
  have H := (((hasDerivAt_pow 2 ρ).const_sub 1).log h1).const_mul (-((q - 1) / 2))
  refine H.congr_deriv ?_
  unfold inside₁
  norm_num
  field_simp

theorem hasDerivAt_inside₁ {q ρ : ℝ} (h : ρ ^ 2 < 1) : HasDerivAt (inside₁ q) (inside₂ q ρ) ρ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 h).ne'
  have H := ((hasDerivAt_id' (x := ρ)).const_mul (q - 1)).div ((hasDerivAt_pow 2 ρ).const_sub 1) h1
  refine H.congr_deriv ?_
  unfold inside₂
  norm_num
  field_simp
  ring

theorem hasDerivAt_inside₂ {q ρ : ℝ} (h : ρ ^ 2 < 1) : HasDerivAt (inside₂ q) (inside₃ q ρ) ρ := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.2 h).ne'
  have H := (((hasDerivAt_pow 2 ρ).const_add 1).const_mul (q - 1)).div
    (((hasDerivAt_pow 2 ρ).const_sub 1).pow 2) (pow_ne_zero 2 h1)
  refine H.congr_deriv ?_
  unfold inside₃
  norm_num
  field_simp
  ring

theorem hasDerivAt_outsideForm {q ρ : ℝ} (hq : 0 < q) (h : 1 / q < ρ) :
    HasDerivAt (outsideForm q) (outside₁ q ρ) ρ := by
  have hρ : 0 < ρ := lt_trans (by positivity) h
  have hqρ : 1 < q * ρ := by rwa [div_lt_iff₀ hq, mul_comm] at h
  have h2 : 1 < q ^ 2 * ρ ^ 2 := by nlinarith
  have n1 : q * ρ ^ 2 ≠ 0 := by positivity
  have n2 : q ^ 2 * ρ ^ 2 ≠ 0 := by positivity
  have n3 : q ^ 2 * ρ ^ 2 - 1 ≠ 0 := by linarith
  have n4 : 1 - 1 / (q ^ 2 * ρ ^ 2) ≠ 0 := by
    exact (sub_pos.2 ((div_lt_one (by positivity)).2 h2)).ne'
  have H := (((hasDerivAt_pow 2 ρ).const_mul q).log n1).sub
    ((((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_const ρ (1 : ℝ)).div
      ((hasDerivAt_pow 2 ρ).const_mul (q ^ 2)) n2)).log n4).const_mul ((q - 1) / 2))
  refine H.congr_deriv ?_
  unfold outside₁
  norm_num
  field_simp
  ring

theorem hasDerivAt_outside₁ {q ρ : ℝ} (hq : 0 < q) (h : 1 / q < ρ) :
    HasDerivAt (outside₁ q) (outside₂ q ρ) ρ := by
  have hρ : 0 < ρ := lt_trans (by positivity) h
  have hqρ : 1 < q * ρ := by rwa [div_lt_iff₀ hq, mul_comm] at h
  have n3 : q ^ 2 * ρ ^ 2 - 1 ≠ 0 := by nlinarith
  have H := ((((hasDerivAt_pow 2 ρ).const_mul (2 * q ^ 2)).sub_const q).sub_const 1).div
    ((hasDerivAt_id' (x := ρ)).mul (((hasDerivAt_pow 2 ρ).const_mul (q ^ 2)).sub_const 1))
    (mul_ne_zero hρ.ne' n3)
  refine H.congr_deriv ?_
  unfold outside₂
  norm_num
  field_simp
  ring

theorem hasDerivAt_outside₂ {q ρ : ℝ} (hq : 0 < q) (h : 1 / q < ρ) :
    HasDerivAt (outside₂ q) (outside₃ q ρ) ρ := by
  have hρ : 0 < ρ := lt_trans (by positivity) h
  have hqρ : 1 < q * ρ := by rwa [div_lt_iff₀ hq, mul_comm] at h
  have n3 : q ^ 2 * ρ ^ 2 - 1 ≠ 0 := by nlinarith
  have H := (((((((hasDerivAt_pow 4 ρ).const_mul (2 * q ^ 4)).sub ((hasDerivAt_pow 2 ρ).const_mul (3 * q ^ 3))).sub
      ((hasDerivAt_pow 2 ρ).const_mul (q ^ 2))).add_const q).add_const 1).neg).div
    ((hasDerivAt_pow 2 ρ).mul ((((hasDerivAt_pow 2 ρ).const_mul (q ^ 2)).sub_const 1).pow 2))
    (mul_ne_zero (pow_ne_zero 2 hρ.ne') (pow_ne_zero 2 n3))
  refine H.congr_deriv ?_
  unfold outside₃
  norm_num
  field_simp
  ring

/-- Three derivatives from explicit ones on an open set. -/
theorem iteratedDeriv_eq_of_hasDerivAt {f f₁ f₂ f₃ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (h₁ : ∀ x ∈ U, HasDerivAt f (f₁ x) x) (h₂ : ∀ x ∈ U, HasDerivAt f₁ (f₂ x) x)
    (h₃ : ∀ x ∈ U, HasDerivAt f₂ (f₃ x) x) {x : ℝ} (hx : x ∈ U) :
    iteratedDeriv 1 f x = f₁ x ∧ iteratedDeriv 2 f x = f₂ x ∧ iteratedDeriv 3 f x = f₃ x := by
  have e1 : ∀ y ∈ U, iteratedDeriv 1 f y = f₁ y := fun y hy => by
    rw [iteratedDeriv_one]; exact (h₁ y hy).deriv
  have e2 : ∀ y ∈ U, iteratedDeriv 2 f y = f₂ y := fun y hy => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) e1).deriv_eq]
    exact (h₂ y hy).deriv
  have e3 : ∀ y ∈ U, iteratedDeriv 3 f y = f₃ y := fun y hy => by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) e2).deriv_eq]
    exact (h₃ y hy).deriv
  exact ⟨e1 x hx, e2 x hx, e3 x hx⟩

theorem iteratedDeriv_insideForm {q ρ : ℝ} (h : ρ ^ 2 < 1) :
    iteratedDeriv 1 (insideForm q) ρ = inside₁ q ρ ∧ iteratedDeriv 2 (insideForm q) ρ = inside₂ q ρ ∧
      iteratedDeriv 3 (insideForm q) ρ = inside₃ q ρ := by
  have hU : ∀ x ∈ Ioo (-1 : ℝ) 1, x ^ 2 < 1 := fun x hx => (sq_lt_one_iff_abs_lt_one x).2 (abs_lt.2 hx)
  exact iteratedDeriv_eq_of_hasDerivAt isOpen_Ioo (fun x hx => hasDerivAt_insideForm (hU x hx))
    (fun x hx => hasDerivAt_inside₁ (hU x hx)) (fun x hx => hasDerivAt_inside₂ (hU x hx))
    (abs_lt.1 ((sq_lt_one_iff_abs_lt_one ρ).1 h))

theorem iteratedDeriv_outsideForm {q ρ : ℝ} (hq : 0 < q) (h : 1 / q < ρ) :
    iteratedDeriv 1 (outsideForm q) ρ = outside₁ q ρ ∧ iteratedDeriv 2 (outsideForm q) ρ = outside₂ q ρ ∧
      iteratedDeriv 3 (outsideForm q) ρ = outside₃ q ρ :=
  iteratedDeriv_eq_of_hasDerivAt isOpen_Ioi (fun _ hx => hasDerivAt_outsideForm hq hx)
    (fun _ hx => hasDerivAt_outside₁ hq hx) (fun _ hx => hasDerivAt_outside₂ hq hx) h

theorem one_lt_sqrt_of_one_lt {q : ℝ} (hq : 1 < q) : 1 < √q := by
  have := Real.sqrt_lt_sqrt zero_le_one hq
  rwa [Real.sqrt_one] at this

/-- The Ramanujan radius `ρ₀ = 1/√q` is where `qρ² = 1`. -/
theorem ramanujan_sq {q : ℝ} (hq : 0 < q) : q * (1 / √q) ^ 2 = 1 := by
  rw [div_pow, one_pow, sq_sqrt hq.le]; field_simp

/-- **The Hawking–Page radius `ρ = 1` lies outside the Ramanujan radius**: `1/√q < 1` for `q > 1`. -/
theorem ramanujan_lt_one {q : ℝ} (hq : 1 < q) : 1 / √q < 1 :=
  (div_lt_one (by linarith [one_lt_sqrt_of_one_lt hq])).2 (one_lt_sqrt_of_one_lt hq)

theorem inv_lt_ramanujan {q : ℝ} (hq : 1 < q) : 1 / q < 1 / √q := by
  have hs := one_lt_sqrt_of_one_lt hq
  have hss : √q < q := by nlinarith [sq_sqrt (show (0 : ℝ) ≤ q by linarith)]
  exact one_div_lt_one_div_of_lt (by linarith) hss

theorem one_lt_mul_sq {q ρ : ℝ} (hq : 0 < q) (h : 1 / √q < ρ) : 1 < q * ρ ^ 2 := by
  have hs : 0 < √q := sqrt_pos.2 hq
  have h1 : 1 < √q * ρ := by rw [div_lt_iff₀ hs] at h; linarith
  have e : q * ρ ^ 2 = (√q * ρ) ^ 2 := by rw [mul_pow, sq_sqrt hq.le]
  rw [e]; nlinarith

theorem inside₁_ramanujan {q : ℝ} (hq : 1 < q) : inside₁ q (1 / √q) = √q := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  unfold inside₁
  field_simp

theorem outside₁_ramanujan {q : ℝ} (hq : 1 < q) : outside₁ q (1 / √q) = √q := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have e : (s ^ 2) ^ 2 * (1 / s) ^ 2 = s ^ 2 := by field_simp
  unfold outside₁
  rw [e]
  field_simp
  ring

theorem inside₂_ramanujan {q : ℝ} (hq : 1 < q) : inside₂ q (1 / √q) = q * (q + 1) / (q - 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  unfold inside₂
  field_simp

theorem outside₂_ramanujan {q : ℝ} (hq : 1 < q) : outside₂ q (1 / √q) = q * (q + 1) / (q - 1) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have e : (s ^ 2) ^ 2 * (1 / s) ^ 2 = s ^ 2 := by field_simp
  unfold outside₂
  rw [e]
  field_simp
  ring

theorem inside₃_ramanujan {q : ℝ} (hq : 1 < q) :
    inside₃ q (1 / √q) = 2 * (3 * q + 1) * q * √q / (q - 1) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  unfold inside₃
  field_simp
  ring

theorem outside₃_ramanujan {q : ℝ} (hq : 1 < q) :
    outside₃ q (1 / √q) = -2 * (4 * q ^ 2 + q - 1) * q * √q / (q - 1) ^ 2 := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 < s ∧ q = s ^ 2 :=
    ⟨√q, one_lt_sqrt_of_one_lt hq, (sq_sqrt (by linarith)).symm⟩
  rw [Real.sqrt_sq (by linarith)]
  have h0 : s ≠ 0 := by positivity
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have e : (s ^ 2) ^ 2 * (1 / s) ^ 2 = s ^ 2 := by field_simp
  unfold outside₃
  rw [e]
  field_simp
  ring

/-- **The kink, order zero to two**: at the Ramanujan radius `ρ₀ = 1/√q` the two closed forms agree, with their first
derivatives (both `√q`) and their second derivatives (both `q(q + 1)/(q − 1)`). -/
theorem kink_smooth {q : ℝ} (hq : 1 < q) :
    insideForm q (1 / √q) = outsideForm q (1 / √q) ∧
    iteratedDeriv 1 (insideForm q) (1 / √q) = √q ∧ iteratedDeriv 1 (outsideForm q) (1 / √q) = √q ∧
    iteratedDeriv 2 (insideForm q) (1 / √q) = q * (q + 1) / (q - 1) ∧
    iteratedDeriv 2 (outsideForm q) (1 / √q) = q * (q + 1) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hin : (1 / √q) ^ 2 < 1 := by
    have h := ramanujan_lt_one hq
    have h0 : 0 < 1 / √q := by positivity
    nlinarith
  obtain ⟨a1, a2, -⟩ := iteratedDeriv_insideForm (q := q) hin
  obtain ⟨b1, b2, -⟩ := iteratedDeriv_outsideForm hq0 (inv_lt_ramanujan hq)
  exact ⟨insideForm_eq_outsideForm hq0 (ramanujan_sq hq0), by rw [a1, inside₁_ramanujan hq],
    by rw [b1, outside₁_ramanujan hq], by rw [a2, inside₂_ramanujan hq], by rw [b2, outside₂_ramanujan hq]⟩

/-- **The kink, order three**: the third derivative of the joined average jumps at the Ramanujan radius by
`−8(q + 1)q^{5/2}/(q − 1)²` (outside minus inside); inside it is `2(3q + 1)q^{3/2}/(q − 1)²`, outside
`−2(4q² + q − 1)q^{3/2}/(q − 1)²`. -/
theorem kink_third {q : ℝ} (hq : 1 < q) :
    iteratedDeriv 3 (insideForm q) (1 / √q) = 2 * (3 * q + 1) * q * √q / (q - 1) ^ 2 ∧
    iteratedDeriv 3 (outsideForm q) (1 / √q) = -2 * (4 * q ^ 2 + q - 1) * q * √q / (q - 1) ^ 2 ∧
    iteratedDeriv 3 (outsideForm q) (1 / √q) - iteratedDeriv 3 (insideForm q) (1 / √q) =
      -8 * (q + 1) * q ^ 2 * √q / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hin : (1 / √q) ^ 2 < 1 := by
    have h := ramanujan_lt_one hq
    have h0 : 0 < 1 / √q := by positivity
    nlinarith
  obtain ⟨-, -, a3⟩ := iteratedDeriv_insideForm (q := q) hin
  obtain ⟨-, -, b3⟩ := iteratedDeriv_outsideForm hq0 (inv_lt_ramanujan hq)
  rw [a3, b3, inside₃_ramanujan hq, outside₃_ramanujan hq]
  refine ⟨rfl, rfl, ?_⟩
  have h1 : q - 1 ≠ 0 := by linarith
  field_simp
  ring

/-! ## The negative: the inside formula fails between the Ramanujan radius and Hawking–Page -/

/-- **The difference of the two closed forms has a double zero at the Ramanujan radius**:
`d/dρ (inside − outside) = (q + 1)(qρ² − 1)²/(ρ(1 − ρ²)(q²ρ² − 1))` on `1/q < ρ < 1`. -/
theorem hasDerivAt_insideForm_sub_outsideForm {q ρ : ℝ} (hq : 1 < q) (h1 : 1 / q < ρ) (h2 : ρ < 1) :
    HasDerivAt (fun r => insideForm q r - outsideForm q r)
      ((q + 1) * (q * ρ ^ 2 - 1) ^ 2 / (ρ * (1 - ρ ^ 2) * (q ^ 2 * ρ ^ 2 - 1))) ρ := by
  have hq0 : 0 < q := by linarith
  have hρ : 0 < ρ := lt_trans (by positivity) h1
  have hqρ : 1 < q * ρ := by rwa [div_lt_iff₀ hq0, mul_comm] at h1
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have n1 : 1 - ρ ^ 2 ≠ 0 := by linarith
  have n3 : q ^ 2 * ρ ^ 2 - 1 ≠ 0 := by nlinarith
  refine ((hasDerivAt_insideForm hρ2).sub (hasDerivAt_outsideForm hq0 h1)).congr_deriv ?_
  unfold inside₁ outside₁
  field_simp
  ring

/-- **Strictly below the inside formula**: for `1/√q < ρ < 1` the reflected form is strictly less than Hartnoll–Yang's
inside form. -/
theorem outsideForm_lt_insideForm {q ρ : ℝ} (hq : 1 < q) (h1 : 1 / √q < ρ) (h2 : ρ < 1) :
    outsideForm q ρ < insideForm q ρ := by
  have hq0 : 0 < q := by linarith
  have hlt := inv_lt_ramanujan hq
  have hr1 := ramanujan_lt_one hq
  set D : ℝ → ℝ := fun r => insideForm q r - outsideForm q r with hDdef
  have hD : ∀ r ∈ Ico (1 / √q) 1, HasDerivAt D
      ((q + 1) * (q * r ^ 2 - 1) ^ 2 / (r * (1 - r ^ 2) * (q ^ 2 * r ^ 2 - 1))) r :=
    fun r hr => hasDerivAt_insideForm_sub_outsideForm hq (lt_of_lt_of_le hlt hr.1) hr.2
  have hmono : StrictMonoOn D (Ico (1 / √q) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt) (fun r hr => ?_)
    rw [interior_Ico] at hr
    rw [(hD r ⟨hr.1.le, hr.2⟩).deriv]
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    have hq1 : 1 < q * r ^ 2 := one_lt_mul_sq hq0 hr.1
    have hqr : 1 < q ^ 2 * r ^ 2 := by nlinarith
    apply div_pos (mul_pos (by linarith) (pow_pos (by linarith) 2))
    exact mul_pos (mul_pos hr0 (by nlinarith [hr.2])) (by linarith)
  have hlt' := hmono ⟨le_rfl, hr1⟩ ⟨h1.le, h2⟩ h1
  have h0 : D (1 / √q) = 0 := sub_eq_zero.2 (insideForm_eq_outsideForm hq0 (ramanujan_sq hq0))
  simp only [hDdef] at hlt' h0
  linarith

/-- **The inside formula is not the average between the Ramanujan radius and Hawking–Page**: for `1/√q < ρ < 1`,
`A(ρ) < −((q − 1)/2) log(1 − ρ²)`. -/
theorem primonAverage_lt_insideForm {q ρ : ℝ} (hq : 1 < q) (h1 : 1 / √q < ρ) (h2 : ρ < 1) :
    primonAverage q ρ < insideForm q ρ := by
  rw [primonAverage_outside hq (one_lt_mul_sq (by linarith) h1)]
  exact outsideForm_lt_insideForm hq h1 h2

/-- **At the Hawking–Page radius the average is finite**: `A(1) = log q − ((q − 1)/2) log(1 − 1/q²)`. -/
theorem primonAverage_one {q : ℝ} (hq : 1 < q) :
    primonAverage q 1 = Real.log q - ((q - 1) / 2) * Real.log (1 - 1 / q ^ 2) := by
  rw [primonAverage_outside hq (by rw [one_pow, mul_one]; exact hq)]
  unfold outsideForm
  rw [one_pow, mul_one, mul_one]

/-- At `q = 2` (`AdS₅`): `A(1) = log 2 − ½ log(3/4)`. -/
theorem primonAverage_one_two : primonAverage 2 1 = Real.log 2 - 1 / 2 * Real.log (3 / 4) := by
  rw [primonAverage_one (by norm_num)]; norm_num

/-- **The inside formula diverges at the Hawking–Page radius**: `−((q − 1)/2) log(1 − ρ²) → +∞` as `ρ → 1⁻`, while the
average is continuous there (`continuous_primonAverage`) with the finite value of `primonAverage_one`. -/
theorem tendsto_insideForm_one {q : ℝ} (hq : 1 < q) : Tendsto (insideForm q) (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_pow 2)).tendsto 1
      rw [one_pow, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
      simp only [mem_Ioi]
      nlinarith [hρ.1, hρ.2]
  exact (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot_of_neg (by linarith)

/-! ## Where the singularity sits: the coldest black hole at the top of the band -/

section Horizon

open RH.HorizonHecke

/-- In the black hole's variables (`RH.HorizonHecke`: `q = d/(d − 2)`, `λ_BH = qρ + 1/ρ`), the horizon factor is
`W = ρ(λ_BH − λ)`. -/
theorem witten_eq_hecke {d ρ : ℝ} (hd : 2 < d) (hρ : ρ ≠ 0) (θ : ℝ) :
    witten (degree d) ρ θ = ρ * (hecke d ρ - 2 * √(degree d) * cos θ) := by
  rw [hecke_eq hd hρ]; unfold witten; field_simp; ring

/-- Every matter value lies at or below the coldest black hole (`matter_le_hecke`), so `W ≥ 0` on the band. -/
theorem witten_nonneg_of_matter_le_hecke {d ρ : ℝ} (hd : 2 < d) (hρ : 0 < ρ) (θ : ℝ) :
    0 ≤ witten (degree d) ρ θ := by
  rw [witten_eq_hecke hd hρ.ne']
  have hs : 0 ≤ √(degree d) := sqrt_nonneg _
  have hR : |2 * √(degree d) * cos θ| ≤ 2 * √(degree d) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * √(degree d))]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one θ)
  exact mul_nonneg hρ.le (sub_nonneg.2 (matter_le_hecke hd hR hρ))

/-- **The integrand's zero touches the band only at the coldest black hole**: for `ρ > 0`, `W = 0` exactly at
`ρ = 1/√q` (`hecke_min`: the minimum temperature is the Ramanujan edge) and `cos θ = 1` (the top of the band,
`λ = 2√q`). -/
theorem witten_eq_zero_iff {d ρ : ℝ} (hd : 2 < d) (hρ : 0 < ρ) (θ : ℝ) :
    witten (degree d) ρ θ = 0 ↔ ρ = 1 / √(degree d) ∧ cos θ = 1 := by
  have hs : 0 < √(degree d) := sqrt_pos.2 (degree_pos hd)
  have e : witten (degree d) ρ θ =
      ρ * (hecke d ρ - 2 * √(degree d)) + 2 * √(degree d) * ρ * (1 - cos θ) := by
    rw [witten_eq_hecke hd hρ.ne']; ring
  have h1 : 0 ≤ ρ * (hecke d ρ - 2 * √(degree d)) :=
    mul_nonneg hρ.le (sub_nonneg.2 (ramanujan_le_hecke hd hρ))
  have hc := cos_le_one θ
  have h2 : 0 ≤ 2 * √(degree d) * ρ * (1 - cos θ) :=
    mul_nonneg (by positivity) (by linarith)
  constructor
  · intro h0
    rw [e] at h0
    have a : ρ * (hecke d ρ - 2 * √(degree d)) = 0 := by linarith
    have b : 2 * √(degree d) * ρ * (1 - cos θ) = 0 := by linarith
    refine ⟨(hecke_eq_ramanujan_iff hd hρ).1 ?_, ?_⟩
    · rcases mul_eq_zero.1 a with h | h
      · exact absurd h hρ.ne'
      · linarith
    · rcases mul_eq_zero.1 b with h | h
      · exfalso
        have : 0 < 2 * √(degree d) * ρ := by positivity
        linarith
      · linarith
  · rintro ⟨hρ', hc'⟩
    rw [e, hρ', hecke_min hd, hc']
    ring

end Horizon

/-- At the Ramanujan radius the horizon factor is the edge's: `W(1/√q, θ) = 2(1 − cos θ) = |1 − e^{iθ}|²`. -/
theorem witten_ramanujan {q : ℝ} (hq : 0 < q) (θ : ℝ) : witten q (1 / √q) θ = 2 * (1 - cos θ) := by
  have hs : √q ≠ 0 := (sqrt_pos.2 hq).ne'
  have hss := sq_sqrt hq.le
  unfold witten
  field_simp
  rw [hss]
  ring

end RH.PrimonAverage
