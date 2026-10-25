/-
# KMLogPotentialProved — the KM log-potential closed form, from the ledger's hand derivation

The five-step derivation (proof.md 2026-07-11 "THE KM LOG-POTENTIAL
FORMULA — DERIVED BY HAND"): angle coordinates, the KM measure as a
Poisson kernel, the Chebyshev-log Fourier series (Abel-regularized),
half-period cosine orthogonality, geometric resummation to the Euler
factor. Target: `km_log_potential_formula`'s statement as a THEOREM
(the census's sole provable-now axiom). Built in verified stages;
every landed lemma pure trio.
-/
import ClassicalRH.KestenMcKay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic

namespace ClassicalRH.KMLogPotentialProved

open Real intervalIntegral
open scoped Topology

/-! ## Stage 1 — the algebraic skeleton -/

/-- **The density identity** (Step 2's numerator): the Poisson-kernel
rearrangement of the angular KM density is the polynomial identity
`(q²+1−2q·cos2φ) − (q−1)(q·cos2φ−1) = 2q(q+1)·sin²φ`. -/
theorem density_identity (q φ : ℝ) :
    (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ)) -
      (q - 1) * (q * Real.cos (2 * φ) - 1) =
    2 * q * (q + 1) * Real.sin φ ^ 2 := by
  rw [Real.cos_two_mul]
  linear_combination (-(2 * q * (q + 1))) * (Real.sin_sq_add_cos_sq φ)

/-- The angular denominator never vanishes for `q > 1`:
`q² + 1 − 2q·cos2φ ≥ (q−1)² > 0`. -/
theorem denom_pos (q φ : ℝ) (hq : 1 < q) :
    0 < q ^ 2 + 1 - 2 * q * Real.cos (2 * φ) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hc : Real.cos (2 * φ) ≤ 1 := Real.cos_le_one (2 * φ)
  nlinarith [sq_nonneg (q - 1), mul_nonneg hq0.le (sub_nonneg.mpr hc)]

/-- `∫₀^π cos(nφ) dφ = sin(nπ)/n` for nonzero real frequency. -/
theorem integral_cos_freq (n : ℝ) (hn : n ≠ 0) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos (n * φ) = Real.sin (n * Real.pi) / n := by
  rw [integral_comp_mul_left Real.cos hn,
    integral_cos]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- `∫₀^π cos(nφ) dφ = 0` for a positive natural frequency. -/
theorem integral_cos_nat (n : ℕ) (hn : 0 < n) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ) = 0 := by
  rw [integral_cos_freq (n : ℝ) (by exact_mod_cast hn.ne')]
  rw [show ((n : ℝ) * Real.pi) = ((n : ℤ) : ℝ) * Real.pi by push_cast; ring]
  rw [Real.sin_int_mul_pi]
  simp

/-- `∫₀^π cos(nφ) dφ = 0` for a nonzero integer frequency (signed form,
for the off-diagonal orthogonality). -/
theorem integral_cos_int (j : ℤ) (hj : j ≠ 0) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ) * φ) = 0 := by
  rw [integral_cos_freq (j : ℝ) (by exact_mod_cast hj)]
  rw [Real.sin_int_mul_pi]
  simp

/-- **Half-period orthogonality, diagonal**: `∫₀^π cos(nφ)² dφ = π/2`
for `n ≥ 1`. -/
theorem integral_cos_sq_freq (n : ℕ) (hn : 0 < n) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ) ^ 2 = Real.pi / 2 := by
  have key : ∀ φ : ℝ, Real.cos ((n : ℝ) * φ) ^ 2
      = 1 / 2 + Real.cos ((2 * (n : ℝ)) * φ) / 2 := by
    intro φ
    rw [Real.cos_sq ((n : ℝ) * φ), mul_assoc]
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 2)
      MeasureTheory.volume 0 Real.pi := _root_.intervalIntegrable_const
  have hint2 : IntervalIntegrable
      (fun φ : ℝ => Real.cos ((2 * (n : ℝ)) * φ) / 2) MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2
  calc ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ) ^ 2
      = ∫ φ in (0 : ℝ)..Real.pi,
          (1 / 2 + Real.cos ((2 * (n : ℝ)) * φ) / 2) := by
        exact integral_congr fun φ _ => key φ
    _ = (∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) / 2)
        + ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((2 * (n : ℝ)) * φ) / 2 :=
        integral_add hint1 hint2
    _ = Real.pi / 2 := by
        rw [integral_div, integral_div,
          integral_const]
        rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring]
        rw [integral_cos_nat (2 * n) (by omega)]
        norm_num [smul_eq_mul]

/-- **Half-period orthogonality, off-diagonal**: distinct positive
frequencies integrate to zero. -/
theorem integral_cos_mul_cos (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (hne : m ≠ k) :
    ∫ φ in (0 : ℝ)..Real.pi,
      Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ) = 0 := by
  have key : ∀ φ : ℝ, Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ)
      = Real.cos ((((m + k : ℕ) : ℝ)) * φ) / 2
        + Real.cos ((((m : ℤ) - k : ℤ) : ℝ) * φ) / 2 := by
    intro φ
    have h1 := Real.cos_add ((m : ℝ) * φ) ((k : ℝ) * φ)
    have h2 := Real.cos_sub ((m : ℝ) * φ) ((k : ℝ) * φ)
    have e1 : (((m + k : ℕ) : ℝ)) * φ = (m : ℝ) * φ + (k : ℝ) * φ := by
      push_cast; ring
    have e2 : ((((m : ℤ) - k : ℤ) : ℝ)) * φ = (m : ℝ) * φ - (k : ℝ) * φ := by
      push_cast; ring
    rw [e1, e2, h1, h2]
    ring
  have hint1 : IntervalIntegrable
      (fun φ : ℝ => Real.cos ((((m + k : ℕ) : ℝ)) * φ) / 2) MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2
  have hint2 : IntervalIntegrable
      (fun φ : ℝ => Real.cos ((((m : ℤ) - k : ℤ) : ℝ) * φ) / 2) MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const 2
  calc ∫ φ in (0 : ℝ)..Real.pi,
        Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ)
      = ∫ φ in (0 : ℝ)..Real.pi,
          (Real.cos ((((m + k : ℕ) : ℝ)) * φ) / 2
            + Real.cos ((((m : ℤ) - k : ℤ) : ℝ) * φ) / 2) :=
        integral_congr fun φ _ => key φ
    _ = (∫ φ in (0 : ℝ)..Real.pi, Real.cos ((((m + k : ℕ) : ℝ)) * φ) / 2)
        + ∫ φ in (0 : ℝ)..Real.pi,
            Real.cos ((((m : ℤ) - k : ℤ) : ℝ) * φ) / 2 :=
        integral_add hint1 hint2
    _ = 0 := by
        rw [integral_div, integral_div]
        rw [integral_cos_nat (m + k) (by omega)]
        rw [integral_cos_int ((m : ℤ) - k)
          (sub_ne_zero.mpr (by exact_mod_cast hne))]
        norm_num

/-- **The RHS in Euler-factor form** (Step 5's endpoint): the axiom's
right side equals `−π(q−1)·½·log((q²−2q·cos2θ+1)/q²)`. -/
theorem rhs_euler_form (q θ : ℝ) (hq : 1 < q) :
    Real.pi * (q - 1) *
      (Real.log q - (1 / 2) * Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1)) =
    -(Real.pi * (q - 1) *
      ((1 / 2) * Real.log ((q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) / q ^ 2))) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have harg : (0 : ℝ) < q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 := by
    have := denom_pos q θ hq
    linarith
  rw [Real.log_div harg.ne' (by positivity), Real.log_pow]
  push_cast
  ring

/-! ## Stage 2 — the Poisson point and its geometric series (Step 2) -/

/-- The Poisson point `z = e^{2iφ}/q` — radius `1/q`, the crystal's
spectral parameter. -/
noncomputable def zq (q φ : ℝ) : ℂ :=
  Complex.exp ((2 * φ : ℝ) * Complex.I) / (q : ℂ)

theorem zq_re (q φ : ℝ) : (zq q φ).re = Real.cos (2 * φ) / q := by
  unfold zq
  rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

theorem zq_im (q φ : ℝ) : (zq q φ).im = Real.sin (2 * φ) / q := by
  unfold zq
  rw [Complex.div_ofReal_im, Complex.exp_ofReal_mul_I_im]

theorem zq_norm (q φ : ℝ) (hq : 0 < q) : ‖zq q φ‖ = 1 / q := by
  unfold zq
  rw [norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg hq.le]

theorem zq_norm_lt_one (q φ : ℝ) (hq : 1 < q) : ‖zq q φ‖ < 1 := by
  rw [zq_norm q φ (by linarith)]
  rw [div_lt_one (by linarith : (0:ℝ) < q)]
  linarith

/-- `1 − z` has norm-square `(q² + 1 − 2q·cos2φ)/q²` — the angular
denominator appears. -/
theorem normSq_one_sub_zq (q φ : ℝ) (hq : 1 < q) :
    Complex.normSq (1 - zq q φ)
      = (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ)) / q ^ 2 := by
  have hq0 : (0 : ℝ) < q := by linarith
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    zq_re, zq_im]
  have hpyth := Real.sin_sq_add_cos_sq (2 * φ)
  field_simp
  linear_combination hpyth

/-- **The Poisson sum in closed form** (Step 2's resummation): the real
part of `z/(1−z)` is the density ratio `(q·cos2φ − 1)/(q²+1−2q·cos2φ)`. -/
theorem poisson_closed_form (q φ : ℝ) (hq : 1 < q) :
    (zq q φ / (1 - zq q φ)).re
      = (q * Real.cos (2 * φ) - 1) / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ)) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hden := denom_pos q φ hq
  rw [Complex.div_re, normSq_one_sub_zq q φ hq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    zq_re, zq_im]
  have hpyth := Real.sin_sq_add_cos_sq (2 * φ)
  field_simp
  congr 1
  linear_combination -hpyth

/-- The `(j+1)`-st power's real part: `Re(z^{j+1}) = cos(2(j+1)φ)/q^{j+1}`. -/
theorem zq_pow_re (q φ : ℝ) (hq : 0 < q) (j : ℕ) :
    ((zq q φ) ^ (j + 1)).re
      = Real.cos (2 * ((j : ℝ) + 1) * φ) / q ^ (j + 1) := by
  unfold zq
  rw [div_pow, ← Complex.exp_nat_mul]
  rw [show ((j + 1 : ℕ) : ℂ) * (((2 * φ : ℝ)) * Complex.I)
      = ((2 * ((j : ℝ) + 1) * φ : ℝ)) * Complex.I by push_cast; ring]
  rw [show ((q : ℂ) ^ (j + 1)) = ((q ^ (j + 1) : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]

/-- **The geometric series of the Poisson point** (Step 2, as a
`HasSum`): `Σ_{j≥0} Re(z^{j+1}) = Re(z/(1−z))`. -/
theorem hasSum_zq_pow_re (q φ : ℝ) (hq : 1 < q) :
    HasSum (fun j : ℕ => ((zq q φ) ^ (j + 1)).re)
      ((zq q φ / (1 - zq q φ)).re) := by
  have hlt := zq_norm_lt_one q φ hq
  have hgeom : HasSum (fun j : ℕ => (zq q φ) ^ j) (1 - zq q φ)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hlt
  have hmul : HasSum (fun j : ℕ => zq q φ * (zq q φ) ^ j)
      (zq q φ * (1 - zq q φ)⁻¹) := hgeom.mul_left _
  have hpow : HasSum (fun j : ℕ => (zq q φ) ^ (j + 1))
      (zq q φ * (1 - zq q φ)⁻¹) := by
    convert hmul using 2 with j
    ring
  have := hpow.mapL Complex.reCLM
  simpa [div_eq_mul_inv] using this

/-- **The density's cosine series** (Step 2's endpoint): pointwise on
angles, `(q·cos2φ−1)/(q²+1−2q·cos2φ) = Σ_{j≥1} cos(2jφ)/q^j`. -/
theorem hasSum_density_series (q φ : ℝ) (hq : 1 < q) :
    HasSum (fun j : ℕ => Real.cos (2 * ((j : ℝ) + 1) * φ) / q ^ (j + 1))
      ((q * Real.cos (2 * φ) - 1) / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ))) := by
  have h := hasSum_zq_pow_re q φ hq
  rw [poisson_closed_form q φ hq] at h
  refine h.congr_fun fun j => ?_
  exact (zq_pow_re q φ (by linarith) j).symm

/-! ## Stage 3 — the moments of the Poisson part (Steps 3–4) -/

/-- The Poisson ratio `S(φ) = (q·cos2φ − 1)/(q²+1−2q·cos2φ)`. -/
noncomputable def poissonS (q φ : ℝ) : ℝ :=
  (q * Real.cos (2 * φ) - 1) / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ))

/-- The `j`-th series term weighted by a cosine probe. -/
noncomputable def momentTerm (q : ℝ) (n : ℕ) (j : ℕ) (φ : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * φ) * (Real.cos (2 * ((j : ℝ) + 1) * φ) / q ^ (j + 1))

theorem momentTerm_continuous (q : ℝ) (n j : ℕ) :
    Continuous (momentTerm q n j) := by
  unfold momentTerm
  fun_prop

theorem momentTerm_bound (q : ℝ) (hq : 1 < q) (n j : ℕ) (φ : ℝ) :
    ‖momentTerm q n j φ‖ ≤ (1 / q) ^ (j + 1) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hpow : (0 : ℝ) < q ^ (j + 1) := by positivity
  have h1 := Real.abs_cos_le_one ((n : ℝ) * φ)
  have h2 := Real.abs_cos_le_one (2 * ((j : ℝ) + 1) * φ)
  unfold momentTerm
  rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hpow, div_pow, one_pow]
  calc |Real.cos ((n : ℝ) * φ)| * (|Real.cos (2 * ((j : ℝ) + 1) * φ)| / q ^ (j + 1))
      ≤ 1 * (1 / q ^ (j + 1)) := by gcongr
    _ = 1 / q ^ (j + 1) := one_mul _

/-- **The moment engine** (Steps 3–4's swap): the cosine probe against
the Poisson ratio is the sum of its orthogonality terms — dominated
term-by-term by the geometric series, so the sum and the integral
commute. -/
theorem hasSum_integral_cos_mul_poisson (q : ℝ) (hq : 1 < q) (n : ℕ) :
    HasSum
      (fun j : ℕ =>
        (∫ φ in (0 : ℝ)..Real.pi,
          Real.cos ((n : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ)) / q ^ (j + 1))
      (∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ) * poissonS q φ) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi) with hμ
  have hIoc : ∀ f : ℝ → ℝ,
      (∫ φ in (0 : ℝ)..Real.pi, f φ) = ∫ φ, f φ ∂μ := fun f =>
    intervalIntegral.integral_of_le hle
  have hF_int : ∀ j : ℕ, MeasureTheory.Integrable (momentTerm q n j) μ :=
    fun j => (momentTerm_continuous q n j).integrableOn_Ioc
  have hconst : ∀ j : ℕ,
      (∫ φ, ‖momentTerm q n j φ‖ ∂μ) ≤ Real.pi * (1 / q) ^ (j + 1) := by
    intro j
    calc (∫ φ, ‖momentTerm q n j φ‖ ∂μ)
        ≤ ∫ _, (1 / q) ^ (j + 1) ∂μ := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun φ => norm_nonneg _
          · exact continuous_const.integrableOn_Ioc
          · exact Filter.Eventually.of_forall (momentTerm_bound q hq n j)
      _ = Real.pi * (1 / q) ^ (j + 1) := by
          rw [MeasureTheory.integral_const]
          simp [MeasureTheory.Measure.real, hμ,
            MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal Real.pi_pos.le]
  have hF_sum : Summable fun j : ℕ => ∫ φ, ‖momentTerm q n j φ‖ ∂μ := by
    apply Summable.of_nonneg_of_le
      (fun j => MeasureTheory.integral_nonneg fun φ => norm_nonneg _) hconst
    have hgeom : Summable fun j : ℕ => (1 / q) ^ j :=
      summable_geometric_of_lt_one (by positivity)
        (by rw [div_lt_one hq0]; linarith)
    exact (hgeom.mul_left (Real.pi * (1 / q))).congr
      (fun j => by rw [pow_succ]; ring)
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    hF_int hF_sum
  have hptwise : (fun φ => ∑' j, momentTerm q n j φ)
      = fun φ => Real.cos ((n : ℝ) * φ) * poissonS q φ := by
    funext φ
    exact ((hasSum_density_series q φ hq).mul_left
      (Real.cos ((n : ℝ) * φ))).tsum_eq
  rw [hptwise] at hswap
  have hterm : ∀ j : ℕ,
      (∫ φ, momentTerm q n j φ ∂μ)
        = (∫ φ in (0 : ℝ)..Real.pi,
            Real.cos ((n : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ)) / q ^ (j + 1) := by
    intro j
    have hfn : momentTerm q n j = fun φ =>
        (Real.cos ((n : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ)) / q ^ (j + 1) := by
      funext φ; unfold momentTerm; ring
    rw [hfn, MeasureTheory.integral_div,
      hIoc (fun φ => Real.cos ((n : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ))]
  rw [hIoc (fun φ => Real.cos ((n : ℝ) * φ) * poissonS q φ)]
  exact hswap.congr_fun fun j => (hterm j).symm

/-! ## Stage 4 — the moments in closed form (Step 4's orthogonality) -/

/-- **The even moments** (Step 4): `∫₀^π cos(2j₀φ)·S(φ) dφ = π/(2q^{j₀})`
— the Poisson coefficients read off by orthogonality. -/
theorem integral_cos_mul_poissonS_even (q : ℝ) (hq : 1 < q) (j₀ : ℕ) (hj : 0 < j₀) :
    ∫ φ in (0 : ℝ)..Real.pi,
      Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * poissonS q φ
      = Real.pi / (2 * q ^ j₀) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hengine := hasSum_integral_cos_mul_poisson q hq (2 * j₀)
  have hg : ∀ j : ℕ,
      (∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ))
      = if j = j₀ - 1 then Real.pi / 2 else 0 := by
    intro j
    have hcast : ∀ φ : ℝ, Real.cos (2 * ((j : ℝ) + 1) * φ)
        = Real.cos (((2 * (j + 1) : ℕ) : ℝ) * φ) := by
      intro φ; congr 1; push_cast; ring
    simp only [hcast]
    by_cases hcase : j = j₀ - 1
    · subst hcase
      have hfreq : (2 * (j₀ - 1 + 1) : ℕ) = 2 * j₀ := by omega
      rw [hfreq, if_pos rfl]
      have hsq : ∀ φ : ℝ, Real.cos (((2 * j₀ : ℕ) : ℝ) * φ)
          * Real.cos (((2 * j₀ : ℕ) : ℝ) * φ)
          = Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) ^ 2 := by
        intro φ; rw [pow_two]
      simp only [hsq]
      exact integral_cos_sq_freq (2 * j₀) (by omega)
    · rw [if_neg hcase]
      exact integral_cos_mul_cos (2 * j₀) (2 * (j + 1)) (by omega) (by omega)
        (by omega)
  have hfun : (fun j : ℕ =>
      (∫ φ in (0 : ℝ)..Real.pi,
        Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ))
        / q ^ (j + 1))
      = fun j : ℕ => if j = j₀ - 1 then Real.pi / (2 * q ^ j₀) else 0 := by
    funext j
    rw [hg j]
    by_cases hcase : j = j₀ - 1
    · subst hcase
      rw [if_pos rfl, if_pos rfl]
      rw [show j₀ - 1 + 1 = j₀ by omega]
      rw [div_div]
    · rw [if_neg hcase, if_neg hcase, zero_div]
  rw [hfun] at hengine
  have hsingle : HasSum
      (fun j : ℕ => if j = j₀ - 1 then Real.pi / (2 * q ^ j₀) else 0)
      (Real.pi / (2 * q ^ j₀)) := by
    have := hasSum_ite_eq (j₀ - 1) (Real.pi / (2 * q ^ j₀))
    exact this.congr_fun fun j => by
      by_cases hcase : j = j₀ - 1 <;> simp [hcase]
  exact (hengine.unique hsingle).symm ▸ rfl

/-- **The odd moments vanish** (Step 4): odd probes are orthogonal to
every even harmonic of the Poisson series. -/
theorem integral_cos_mul_poissonS_odd (q : ℝ) (hq : 1 < q) (m : ℕ) (hodd : ¬ 2 ∣ m)
    (hm : 0 < m) :
    ∫ φ in (0 : ℝ)..Real.pi,
      Real.cos ((m : ℝ) * φ) * poissonS q φ = 0 := by
  have hengine := hasSum_integral_cos_mul_poisson q hq m
  have hg : ∀ j : ℕ,
      (∫ φ in (0 : ℝ)..Real.pi,
        Real.cos ((m : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ)) = 0 := by
    intro j
    have hcast : ∀ φ : ℝ, Real.cos (2 * ((j : ℝ) + 1) * φ)
        = Real.cos (((2 * (j + 1) : ℕ) : ℝ) * φ) := by
      intro φ; congr 1; push_cast; ring
    simp only [hcast]
    exact integral_cos_mul_cos m (2 * (j + 1)) hm (by omega)
      (by intro h; exact hodd ⟨j + 1, by omega⟩)
  have hfun : (fun j : ℕ =>
      (∫ φ in (0 : ℝ)..Real.pi,
        Real.cos ((m : ℝ) * φ) * Real.cos (2 * ((j : ℝ) + 1) * φ)) / q ^ (j + 1))
      = fun _ : ℕ => (0 : ℝ) := by
    funext j; rw [hg j, zero_div]
  rw [hfun] at hengine
  exact (hengine.unique hasSum_zero).symm ▸ rfl

/-! ## Stage 5 — the Abel-regularized log kernel (Step 3) -/

/-- One log factor at Abel radius `r`: `log‖1 − r·e^{iψ}‖`. -/
noncomputable def logFactor (r ψ : ℝ) : ℝ :=
  Real.log ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖

/-- The paired Abel kernel `L_r(θ,φ)`; at `r = 1` it is the true log
kernel `log|2cosθ − 2cosφ|`. -/
noncomputable def abelL (r θ φ : ℝ) : ℝ :=
  logFactor r (θ - φ) + logFactor r (θ + φ)

/-- **The log factor's cosine series** (the Taylor series of `−log(1−z)`
through the real part). -/
theorem hasSum_logFactor (r ψ : ℝ) (hr : |r| < 1) :
    HasSum (fun n : ℕ => -(r ^ n * Real.cos ((n : ℝ) * ψ) / n))
      (logFactor r ψ) := by
  set z : ℂ := (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I) with hz
  have hznorm : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_eq_abs]
    exact hr
  have htaylor := Complex.hasSum_taylorSeries_neg_log hznorm
  have hre := htaylor.mapL Complex.reCLM
  have hterm : ∀ n : ℕ, Complex.reCLM (z ^ n / (n : ℂ))
      = r ^ n * Real.cos ((n : ℝ) * ψ) / n := by
    intro n
    have hzpow : z ^ n = ((r ^ n : ℝ) : ℂ)
        * Complex.exp (((n : ℝ) * ψ : ℝ) * Complex.I) := by
      rw [hz, mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    rw [show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.reCLM_apply, Complex.div_ofReal_re, hzpow,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hval : Complex.reCLM (-Complex.log (1 - z)) = -logFactor r ψ := by
    rw [Complex.reCLM_apply, Complex.neg_re, Complex.log_re]
    rfl
  rw [hval] at hre
  have := hre.neg
  simp only [neg_neg] at this
  refine this.congr_fun fun n => ?_
  rw [← hterm n]

/-- **The paired kernel's series** (product-to-sum): `L_r(θ,φ) =
−Σ_n (2rⁿ/n)·cos(nθ)·cos(nφ)`. -/
theorem hasSum_abelL (r θ φ : ℝ) (hr : |r| < 1) :
    HasSum (fun n : ℕ =>
        -(2 * r ^ n * Real.cos ((n : ℝ) * θ) * Real.cos ((n : ℝ) * φ) / n))
      (abelL r θ φ) := by
  have h1 := hasSum_logFactor r (θ - φ) hr
  have h2 := hasSum_logFactor r (θ + φ) hr
  have hadd := h1.add h2
  refine hadd.congr_fun fun n => ?_
  have hsum : Real.cos ((n : ℝ) * (θ - φ)) + Real.cos ((n : ℝ) * (θ + φ))
      = 2 * Real.cos ((n : ℝ) * θ) * Real.cos ((n : ℝ) * φ) := by
    have hc1 := Real.cos_sub ((n : ℝ) * θ) ((n : ℝ) * φ)
    have hc2 := Real.cos_add ((n : ℝ) * θ) ((n : ℝ) * φ)
    have e1 : (n : ℝ) * (θ - φ) = (n : ℝ) * θ - (n : ℝ) * φ := by ring
    have e2 : (n : ℝ) * (θ + φ) = (n : ℝ) * θ + (n : ℝ) * φ := by ring
    rw [e1, e2, hc1, hc2]
    ring
  linear_combination (r ^ n / (n : ℝ)) * hsum

/-! ## Stage 6 — the Abel identity at radius r (Steps 3-5 below the singularity) -/

/-- The working angular density `W(φ) = 2 − 2(q−1)·S(φ)` — the KM
measure in angle coordinates times the Jacobian, via `density_identity`. -/
noncomputable def angularW (q φ : ℝ) : ℝ := 2 - 2 * (q - 1) * poissonS q φ

theorem poissonS_continuous (q : ℝ) (hq : 1 < q) : Continuous (poissonS q) := by
  unfold poissonS
  apply Continuous.div (by fun_prop) (by fun_prop)
  exact fun φ => (denom_pos q φ hq).ne'

theorem angularW_continuous (q : ℝ) (hq : 1 < q) : Continuous (angularW q) := by
  unfold angularW
  exact continuous_const.sub (continuous_const.mul (poissonS_continuous q hq))

theorem poissonS_abs_le (q : ℝ) (hq : 1 < q) (φ : ℝ) :
    |poissonS q φ| ≤ (q + 1) / (q - 1) ^ 2 := by
  have hden := denom_pos q φ hq
  have hden_ge : (q - 1) ^ 2 ≤ q ^ 2 + 1 - 2 * q * Real.cos (2 * φ) := by
    have hc := Real.cos_le_one (2 * φ)
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ q) (sub_nonneg.mpr hc)]
  have hnum : |q * Real.cos (2 * φ) - 1| ≤ q + 1 := by
    have h1 := Real.neg_one_le_cos (2 * φ)
    have h2 := Real.cos_le_one (2 * φ)
    rw [abs_le]
    constructor <;> nlinarith
  unfold poissonS
  rw [abs_div, abs_of_pos hden]
  calc |q * Real.cos (2 * φ) - 1| / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ))
      ≤ (q + 1) / (q - 1) ^ 2 := by
        apply div_le_div₀ (by linarith) hnum (pow_pos (by linarith : (0:ℝ) < q - 1) 2) hden_ge

theorem angularW_abs_le (q : ℝ) (hq : 1 < q) (φ : ℝ) :
    |angularW q φ| ≤ 2 + 2 * (q + 1) / (q - 1) := by
  have hS := poissonS_abs_le q hq φ
  unfold angularW
  have h1 : |2 - 2 * (q - 1) * poissonS q φ|
      ≤ 2 + |2 * (q - 1) * poissonS q φ| := by
    have h0 := norm_add_le (2 : ℝ) (-(2 * (q - 1) * poissonS q φ))
    simpa [Real.norm_eq_abs, sub_eq_add_neg, abs_neg] using h0
  have h2 : |2 * (q - 1) * poissonS q φ| ≤ 2 * (q + 1) / (q - 1) := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < 2 * (q - 1))]
    calc 2 * (q - 1) * |poissonS q φ|
        ≤ 2 * (q - 1) * ((q + 1) / (q - 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hS (by linarith)
      _ = 2 * (q + 1) / (q - 1) := by
          field_simp
  linarith

/-- **The even moments of `W`**: `∫₀^π cos(2j₀φ)·W(φ)dφ = −π(q−1)/q^{j₀}`. -/
theorem integral_cos_mul_angularW_even (q : ℝ) (hq : 1 < q) (j₀ : ℕ) (hj : 0 < j₀) :
    ∫ φ in (0 : ℝ)..Real.pi,
      Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * angularW q φ
      = -(Real.pi * (q - 1) / q ^ j₀) := by
  have hsplit : ∀ φ : ℝ, Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * angularW q φ
      = 2 * Real.cos (((2 * j₀ : ℕ) : ℝ) * φ)
        - 2 * (q - 1) * (Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * poissonS q φ) := by
    intro φ; unfold angularW; ring
  have hint1 : IntervalIntegrable
      (fun φ : ℝ => 2 * Real.cos (((2 * j₀ : ℕ) : ℝ) * φ))
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint2 : IntervalIntegrable
      (fun φ : ℝ => 2 * (q - 1) * (Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * poissonS q φ))
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((by fun_prop : Continuous fun φ : ℝ =>
      Real.cos (((2 * j₀ : ℕ) : ℝ) * φ)).mul (poissonS_continuous q hq))
  calc ∫ φ in (0 : ℝ)..Real.pi, Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * angularW q φ
      = ∫ φ in (0 : ℝ)..Real.pi,
          (2 * Real.cos (((2 * j₀ : ℕ) : ℝ) * φ)
            - 2 * (q - 1) * (Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * poissonS q φ)) :=
        integral_congr fun φ _ => hsplit φ
    _ = (∫ φ in (0 : ℝ)..Real.pi, 2 * Real.cos (((2 * j₀ : ℕ) : ℝ) * φ))
        - ∫ φ in (0 : ℝ)..Real.pi,
            2 * (q - 1) * (Real.cos (((2 * j₀ : ℕ) : ℝ) * φ) * poissonS q φ) :=
        integral_sub hint1 hint2
    _ = -(Real.pi * (q - 1) / q ^ j₀) := by
        rw [integral_const_mul, integral_const_mul,
          integral_cos_nat (2 * j₀) (by omega),
          integral_cos_mul_poissonS_even q hq j₀ hj]
        field_simp
        ring

/-- **The odd moments of `W` vanish.** -/
theorem integral_cos_mul_angularW_odd (q : ℝ) (hq : 1 < q) (m : ℕ)
    (hodd : ¬ 2 ∣ m) (hm : 0 < m) :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * φ) * angularW q φ = 0 := by
  have hsplit : ∀ φ : ℝ, Real.cos ((m : ℝ) * φ) * angularW q φ
      = 2 * Real.cos ((m : ℝ) * φ)
        - 2 * (q - 1) * (Real.cos ((m : ℝ) * φ) * poissonS q φ) := by
    intro φ; unfold angularW; ring
  have hint1 : IntervalIntegrable (fun φ : ℝ => 2 * Real.cos ((m : ℝ) * φ))
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable; fun_prop
  have hint2 : IntervalIntegrable
      (fun φ : ℝ => 2 * (q - 1) * (Real.cos ((m : ℝ) * φ) * poissonS q φ))
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((by fun_prop : Continuous fun φ : ℝ =>
      Real.cos ((m : ℝ) * φ)).mul (poissonS_continuous q hq))
  calc ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * φ) * angularW q φ
      = ∫ φ in (0 : ℝ)..Real.pi,
          (2 * Real.cos ((m : ℝ) * φ)
            - 2 * (q - 1) * (Real.cos ((m : ℝ) * φ) * poissonS q φ)) :=
        integral_congr fun φ _ => hsplit φ
    _ = (∫ φ in (0 : ℝ)..Real.pi, 2 * Real.cos ((m : ℝ) * φ))
        - ∫ φ in (0 : ℝ)..Real.pi,
            2 * (q - 1) * (Real.cos ((m : ℝ) * φ) * poissonS q φ) :=
        integral_sub hint1 hint2
    _ = 0 := by
        rw [integral_const_mul, integral_const_mul,
          integral_cos_nat m hm,
          integral_cos_mul_poissonS_odd q hq m hodd hm]
        ring

/-- The Abel-series coefficient at frequency `n`. -/
noncomputable def abelCoef (r θ : ℝ) (n : ℕ) : ℝ :=
  -(2 * r ^ n * Real.cos ((n : ℝ) * θ) / n)

theorem abelCoef_abs_le (r θ : ℝ) (hr0 : 0 ≤ r) (n : ℕ) :
    |abelCoef r θ n| ≤ 2 * r ^ n := by
  unfold abelCoef
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · rw [abs_neg, abs_div]
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hn
    have hX : |2 * r ^ n * Real.cos ((n : ℝ) * θ)| ≤ 2 * r ^ n := by
      rw [abs_mul]
      have habs : |2 * r ^ n| = 2 * r ^ n := abs_of_nonneg (by positivity)
      calc |2 * r ^ n| * |Real.cos ((n : ℝ) * θ)|
          ≤ |2 * r ^ n| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = 2 * r ^ n := by rw [habs, mul_one]
    calc |2 * r ^ n * Real.cos ((n : ℝ) * θ)| / |(n : ℝ)|
        ≤ |2 * r ^ n * Real.cos ((n : ℝ) * θ)| := div_le_self (abs_nonneg _) hn1
      _ ≤ 2 * r ^ n := hX

/-- **THE ABEL IDENTITY** (Steps 3–5 at radius `r < 1`): against the
full working density the Abel kernel integrates in closed form —
the Taylor-log series re-emerges at the point `r²/q·e^{2iθ}`. -/
theorem integral_abelL_mul_angularW (q θ r : ℝ) (hq : 1 < q)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ φ in (0 : ℝ)..Real.pi, abelL r θ φ * angularW q φ
      = -(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ)) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hrabs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hr' : |r ^ 2 / q| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hq0]
    nlinarith
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi) with hμ
  have hIoc : ∀ f : ℝ → ℝ,
      (∫ φ in (0 : ℝ)..Real.pi, f φ) = ∫ φ, f φ ∂μ := fun f =>
    intervalIntegral.integral_of_le hle
  set Cw : ℝ := 2 + 2 * (q + 1) / (q - 1) with hCw
  have hCw0 : 0 ≤ Cw := by
    rw [hCw]
    have h : (0 : ℝ) ≤ 2 * (q + 1) / (q - 1) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  set G : ℕ → ℝ → ℝ := fun n φ =>
    abelCoef r θ n * (Real.cos ((n : ℝ) * φ) * angularW q φ) with hG
  have hGcont : ∀ n, Continuous (G n) := by
    intro n
    exact continuous_const.mul ((by fun_prop : Continuous fun φ : ℝ =>
      Real.cos ((n : ℝ) * φ)).mul (angularW_continuous q hq))
  have hGbound : ∀ n φ, ‖G n φ‖ ≤ 2 * r ^ n * Cw := by
    intro n φ
    rw [hG]
    simp only [norm_mul, Real.norm_eq_abs]
    have h1 := abelCoef_abs_le r θ hr0 n
    have h2 := Real.abs_cos_le_one ((n : ℝ) * φ)
    have h3 := angularW_abs_le q hq φ
    calc |abelCoef r θ n| * (|Real.cos ((n : ℝ) * φ)| * |angularW q φ|)
        ≤ (2 * r ^ n) * (1 * Cw) := by
          apply mul_le_mul h1 _ (by positivity) (by positivity)
          exact mul_le_mul h2 (by rw [hCw]; exact h3) (abs_nonneg _) one_pos.le
      _ = 2 * r ^ n * Cw := by ring
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (G n) μ :=
    fun n => (hGcont n).integrableOn_Ioc
  have hconst : ∀ n : ℕ,
      (∫ φ, ‖G n φ‖ ∂μ) ≤ Real.pi * (2 * r ^ n * Cw) := by
    intro n
    calc (∫ φ, ‖G n φ‖ ∂μ)
        ≤ ∫ _, 2 * r ^ n * Cw ∂μ := by
          apply MeasureTheory.integral_mono_of_nonneg
          · exact Filter.Eventually.of_forall fun φ => norm_nonneg _
          · exact continuous_const.integrableOn_Ioc
          · exact Filter.Eventually.of_forall (hGbound n)
      _ = Real.pi * (2 * r ^ n * Cw) := by
          rw [MeasureTheory.integral_const]
          simp [MeasureTheory.Measure.real, hμ,
            MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal Real.pi_pos.le]
  have hF_sum : Summable fun n : ℕ => ∫ φ, ‖G n φ‖ ∂μ := by
    apply Summable.of_nonneg_of_le
      (fun n => MeasureTheory.integral_nonneg fun φ => norm_nonneg _) hconst
    have hgeom : Summable fun n : ℕ => r ^ n :=
      summable_geometric_of_lt_one hr0 hr1
    exact (hgeom.mul_left (Real.pi * 2 * Cw)).congr (fun n => by ring)
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    hF_int hF_sum
  have hptwise : (fun φ => ∑' n, G n φ)
      = fun φ => abelL r θ φ * angularW q φ := by
    funext φ
    have hker := (hasSum_abelL r θ φ hrabs).mul_right (angularW q φ)
    refine HasSum.tsum_eq (hker.congr_fun fun n => ?_)
    rw [hG]
    unfold abelCoef
    ring
  rw [hptwise] at hswap
  have hterm : ∀ n : ℕ, (∫ φ, G n φ ∂μ)
      = abelCoef r θ n
        * ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * φ) * angularW q φ := by
    intro n
    rw [hG]
    rw [MeasureTheory.integral_const_mul,
      hIoc (fun φ => Real.cos ((n : ℝ) * φ) * angularW q φ)]
  have htarget : HasSum
      (fun n : ℕ => Real.pi * (q - 1) * ((r ^ 2 / q) ^ n * Real.cos ((n : ℝ) * (2 * θ)) / n))
      (-(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ))) := by
    have h0 := (hasSum_logFactor (r ^ 2 / q) (2 * θ) hr').mul_left (-(Real.pi * (q - 1)))
    have hv : -(Real.pi * (q - 1)) * logFactor (r ^ 2 / q) (2 * θ)
        = -(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ)) := by ring
    rw [hv] at h0
    exact h0.congr_fun fun n => by ring
  have hmatch : (fun n : ℕ => ∫ φ, G n φ ∂μ) ∘ (fun j : ℕ => 2 * j)
      = fun n : ℕ => Real.pi * (q - 1) * ((r ^ 2 / q) ^ n * Real.cos ((n : ℝ) * (2 * θ)) / n) := by
    funext j
    simp only [Function.comp_apply]
    rw [hterm (2 * j)]
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp [abelCoef]
    · rw [integral_cos_mul_angularW_even q hq j hj]
      unfold abelCoef
      have hcos : Real.cos (((2 * j : ℕ) : ℝ) * θ) = Real.cos ((j : ℝ) * (2 * θ)) := by
        congr 1; push_cast; ring
      have hjne : ((j : ℝ)) ≠ 0 := by exact_mod_cast hj.ne'
      have h2jne : ((2 * j : ℕ) : ℝ) ≠ 0 := by
        push_cast; positivity
      rw [hcos]
      have hpow : (r ^ 2 / q) ^ j = r ^ (2 * j) / q ^ j := by
        rw [div_pow, ← pow_mul]
      rw [hpow]
      field_simp
      push_cast
      ring
  have hinj : Function.Injective (fun j : ℕ => 2 * j) := by
    intro a b h
    dsimp only at h
    omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ => 2 * j) →
      (∫ φ, G n φ ∂μ) = 0 := by
    intro n hn
    have hodd : ¬ 2 ∣ n := by
      intro ⟨c, hc⟩
      exact hn ⟨c, hc.symm⟩
    have hpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd ⟨0, by simp [h0]⟩ hn
      · exact h0
    rw [hterm n, integral_cos_mul_angularW_odd q hq n hodd hpos, mul_zero]
  have hcomp : HasSum ((fun n : ℕ => ∫ φ, G n φ ∂μ) ∘ (fun j : ℕ => 2 * j))
      (-(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ))) := by
    rw [hmatch]
    exact htarget
  have hfull : HasSum (fun n : ℕ => ∫ φ, G n φ ∂μ)
      (-(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ))) :=
    (Function.Injective.hasSum_iff hinj hzero).mp hcomp
  rw [hIoc (fun φ => abelL r θ φ * angularW q φ)]
  exact hswap.unique hfull

/-! ## Stage 7 — the Abel limit r → 1⁻ (the singular kernel reached) -/

/-- The general norm-square: `‖1 − r·e^{iψ}‖² = 1 − 2r·cosψ + r²`. -/
theorem normSq_one_sub_r_exp (r ψ : ℝ) :
    Complex.normSq (1 - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I))
      = 1 - 2 * r * Real.cos ψ + r ^ 2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hpyth := Real.sin_sq_add_cos_sq ψ
  nlinarith [hpyth]

/-- `cos ψ = 1 − 2·sin(ψ/2)²` (the half-angle form). -/
theorem cos_eq_one_sub_two_sin_sq_half (ψ : ℝ) :
    Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
  have h := Real.cos_two_mul (ψ / 2)
  have hpyth := Real.sin_sq_add_cos_sq (ψ / 2)
  have : Real.cos (2 * (ψ / 2)) = Real.cos ψ := by ring_nf
  nlinarith [h, hpyth, this]

/-- **The uniform lower bound**: for `r ∈ [1/2, 1]`,
`|sin(ψ/2)| ≤ ‖1 − r·e^{iψ}‖`. -/
theorem abs_sin_half_le_norm (r ψ : ℝ) (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    |Real.sin (ψ / 2)| ≤ ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ := by
  have hkey : Real.sin (ψ / 2) ^ 2
      ≤ Complex.normSq (1 - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)) := by
    rw [normSq_one_sub_r_exp, cos_eq_one_sub_two_sin_sq_half ψ]
    nlinarith [sq_nonneg (1 - r), sq_nonneg (Real.sin (ψ / 2))]
  calc |Real.sin (ψ / 2)| = Real.sqrt (Real.sin (ψ / 2) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Complex.normSq (1 - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I))) :=
        Real.sqrt_le_sqrt hkey
    _ = ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ := by
        rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The uniform upper bound: `‖1 − r·e^{iψ}‖ ≤ 2` for `|r| ≤ 1`. -/
theorem norm_one_sub_r_exp_le_two (r ψ : ℝ) (hr : |r| ≤ 1) :
    ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ ≤ 2 := by
  calc ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖
      ≤ ‖(1 : ℂ)‖ + ‖(r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := by
        apply add_le_add (le_of_eq (norm_one))
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact hr
    _ = 2 := by norm_num

/-- **The dominator bound**: for `r ∈ [1/2, 1]` and a nonsingular angle,
`|logFactor r ψ| ≤ log 2 + |log|sin(ψ/2)||`. -/
theorem abs_logFactor_le (r ψ : ℝ) (hr : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hs : Real.sin (ψ / 2) ≠ 0) :
    |logFactor r ψ| ≤ Real.log 2 + abs (Real.log |Real.sin (ψ / 2)|) := by
  have hslow := abs_sin_half_le_norm r ψ hr hr1
  have hup := norm_one_sub_r_exp_le_two r ψ (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hspos : 0 < |Real.sin (ψ / 2)| := abs_pos.mpr hs
  have hnormpos : 0 < ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ :=
    lt_of_lt_of_le hspos hslow
  unfold logFactor
  rw [abs_le]
  constructor
  · have h1 : Real.log |Real.sin (ψ / 2)|
        ≤ Real.log ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ :=
      Real.log_le_log hspos hslow
    have h2 : -(abs (Real.log |Real.sin (ψ / 2)|)) ≤ Real.log |Real.sin (ψ / 2)| :=
      neg_abs_le _
    have h3 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith
  · have h1 : Real.log ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖
        ≤ Real.log 2 := Real.log_le_log hnormpos hup
    have h2 : (0 : ℝ) ≤ abs (Real.log |Real.sin (ψ / 2)|) := abs_nonneg _
    linarith

/-- The singular angle set is null: `sin((θ∓φ)/2)` vanishes only on a
countable set of `φ`. -/
theorem singular_set_null (θ : ℝ) :
    MeasureTheory.volume {φ : ℝ | Real.sin ((θ - φ) / 2) = 0
      ∨ Real.sin ((θ + φ) / 2) = 0} = 0 := by
  have hsub : {φ : ℝ | Real.sin ((θ - φ) / 2) = 0 ∨ Real.sin ((θ + φ) / 2) = 0}
      ⊆ (Set.range fun n : ℤ => θ - 2 * (n : ℝ) * Real.pi)
        ∪ (Set.range fun n : ℤ => 2 * (n : ℝ) * Real.pi - θ) := by
    intro φ hφ
    rcases hφ with h | h
    · left
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      exact ⟨n, by linarith⟩
    · right
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
      exact ⟨n, by linarith⟩
  have hcount : ((Set.range fun n : ℤ => θ - 2 * (n : ℝ) * Real.pi)
      ∪ (Set.range fun n : ℤ => 2 * (n : ℝ) * Real.pi - θ)).Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  exact MeasureTheory.measure_mono_null hsub (hcount.measure_zero _)

/-- Continuity in the angle of one Abel log factor, `|r| < 1`. -/
theorem logFactor_continuous_angle (r : ℝ) (hr : |r| < 1) :
    Continuous fun ψ : ℝ => logFactor r ψ := by
  have hinner : Continuous fun ψ : ℝ =>
      (1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun ψ => ?_
  have hpos : (0 : ℝ) < ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ := by
    have h1 : ‖((r : ℝ) : ℂ) * Complex.exp ((ψ : ℝ) * Complex.I)‖ = |r| := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have h2 := norm_sub_norm_le (1 : ℂ) ((r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I))
    rw [norm_one, h1] at h2
    linarith
  show ContinuousAt (Real.log ∘ fun ψ : ℝ =>
    ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖) ψ
  exact ContinuousAt.comp
    (f := fun ψ : ℝ => ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((ψ : ℝ) * Complex.I)‖)
    (Real.continuousAt_log hpos.ne') (hinner.norm.continuousAt)

/-- **THE ABEL LIMIT** (Step 3+5, the singular kernel reached by
dominated convergence): the true-kernel integral takes the Abel
identity's limiting value. -/
theorem integral_abelL_one_mul_angularW (q θ : ℝ) (hq : 1 < q) :
    ∫ φ in (0 : ℝ)..Real.pi, abelL 1 θ φ * angularW q φ
      = -(Real.pi * (q - 1) * logFactor (1 / q) (2 * θ)) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Real.pi) with hμ
  have hIoc : ∀ f : ℝ → ℝ,
      (∫ φ in (0 : ℝ)..Real.pi, f φ) = ∫ φ, f φ ∂μ := fun f =>
    intervalIntegral.integral_of_le hle
  set Cw : ℝ := 2 + 2 * (q + 1) / (q - 1) with hCw
  have hCw0 : 0 ≤ Cw := by
    rw [hCw]
    have h : (0 : ℝ) ≤ 2 * (q + 1) / (q - 1) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  set l : Filter ℝ := nhdsWithin 1 (Set.Iio 1) with hl
  set F : ℝ → ℝ → ℝ := fun r φ => abelL r θ φ * angularW q φ with hF
  set bound : ℝ → ℝ := fun φ =>
    (2 * Real.log 2 + abs (Real.log |Real.sin ((θ - φ) / 2)|)
      + abs (Real.log |Real.sin ((θ + φ) / 2)|)) * Cw with hbound_def
  -- the a.e.-good set
  have hS_null : μ {φ : ℝ | Real.sin ((θ - φ) / 2) = 0
      ∨ Real.sin ((θ + φ) / 2) = 0} = 0 := by
    have h0 := singular_set_null θ
    have hle'' : μ {φ : ℝ | Real.sin ((θ - φ) / 2) = 0
        ∨ Real.sin ((θ + φ) / 2) = 0}
        ≤ MeasureTheory.volume {φ : ℝ | Real.sin ((θ - φ) / 2) = 0
        ∨ Real.sin ((θ + φ) / 2) = 0} := by
      rw [hμ]
      exact MeasureTheory.Measure.le_iff'.mp
        MeasureTheory.Measure.restrict_le_self _
    exact le_antisymm (h0 ▸ hle'') (zero_le _)
  have hae : ∀ᵐ φ ∂μ, Real.sin ((θ - φ) / 2) ≠ 0 ∧ Real.sin ((θ + φ) / 2) ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    convert hS_null using 2
    ext φ
    simp only [Set.mem_setOf_eq]
    tauto
  -- eventual membership window for r
  have hwin : Set.Ioo (1 / 2 : ℝ) 1 ∈ l := by
    rw [hl]
    exact Ioo_mem_nhdsLT (by norm_num)
  -- measurability
  have hmeas : ∀ᶠ r in l, MeasureTheory.AEStronglyMeasurable (F r) μ := by
    filter_upwards [hwin] with r hr
    have hrabs : |r| < 1 := by
      rw [abs_of_nonneg (by linarith [hr.1] : (0:ℝ) ≤ r)]
      exact hr.2
    have hcont : Continuous (F r) := by
      rw [hF]
      apply Continuous.mul _ (angularW_continuous q hq)
      unfold abelL
      exact ((logFactor_continuous_angle r hrabs).comp
        (continuous_const.sub continuous_id)).add
        ((logFactor_continuous_angle r hrabs).comp
        (continuous_const.add continuous_id))
    exact hcont.aestronglyMeasurable
  -- the domination
  have hdom : ∀ᶠ r in l, ∀ᵐ φ ∂μ, ‖F r φ‖ ≤ bound φ := by
    filter_upwards [hwin] with r hr
    filter_upwards [hae] with φ hφ
    have h1 := abs_logFactor_le r (θ - φ) (le_of_lt hr.1) (le_of_lt hr.2) hφ.1
    have h2 := abs_logFactor_le r (θ + φ) (le_of_lt hr.1) (le_of_lt hr.2) hφ.2
    have hW := angularW_abs_le q hq φ
    rw [hF, hbound_def]
    simp only [norm_mul, Real.norm_eq_abs]
    have habsL : |abelL r θ φ|
        ≤ 2 * Real.log 2 + abs (Real.log |Real.sin ((θ - φ) / 2)|)
          + abs (Real.log |Real.sin ((θ + φ) / 2)|) := by
      unfold abelL
      calc |logFactor r (θ - φ) + logFactor r (θ + φ)|
          ≤ |logFactor r (θ - φ)| + |logFactor r (θ + φ)| := by
            simpa [Real.norm_eq_abs] using
              norm_add_le (logFactor r (θ - φ)) (logFactor r (θ + φ))
        _ ≤ (Real.log 2 + abs (Real.log |Real.sin ((θ - φ) / 2)|))
            + (Real.log 2 + abs (Real.log |Real.sin ((θ + φ) / 2)|)) :=
            add_le_add h1 h2
        _ = 2 * Real.log 2 + abs (Real.log |Real.sin ((θ - φ) / 2)|)
            + abs (Real.log |Real.sin ((θ + φ) / 2)|) := by ring
    calc |abelL r θ φ| * |angularW q φ|
        ≤ (2 * Real.log 2 + abs (Real.log |Real.sin ((θ - φ) / 2)|)
            + abs (Real.log |Real.sin ((θ + φ) / 2)|)) * Cw := by
          apply mul_le_mul habsL (by rw [hCw]; exact hW) (abs_nonneg _)
          have := abs_nonneg (abelL r θ φ)
          have h3 : (0:ℝ) ≤ 2 * Real.log 2 :=
            mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
          have h4 := abs_nonneg (Real.log |Real.sin ((θ - φ) / 2)|)
          have h5 := abs_nonneg (Real.log |Real.sin ((θ + φ) / 2)|)
          linarith
      _ = bound φ := by rw [hbound_def]
  -- integrability of the dominator
  have hbound_int : MeasureTheory.Integrable bound μ := by
    have hbase1 : IntervalIntegrable (Real.log ∘ Real.sin)
        MeasureTheory.volume (θ / 2) (θ / 2 - Real.pi / 2) :=
      intervalIntegrable_log_sin
    have hs1 := hbase1.comp_sub_left (θ / 2)
    have hs2 := hs1.comp_mul_left (c := (1 : ℝ) / 2)
    have hg1 : IntervalIntegrable
        (fun φ : ℝ => abs (Real.log |Real.sin ((θ - φ) / 2)|))
        MeasureTheory.volume 0 Real.pi := by
      have heq : (fun φ : ℝ => abs (Real.log |Real.sin ((θ - φ) / 2)|))
          = fun φ : ℝ =>
            ‖(Real.log ∘ Real.sin) (θ / 2 - 1 / 2 * φ)‖ := by
        funext φ
        simp only [Function.comp_apply, Real.norm_eq_abs]
        rw [Real.log_abs]
        congr 2
        ring
      rw [heq]
      have := hs2.norm
      simpa using this
    have hbase2 : IntervalIntegrable (Real.log ∘ Real.sin)
        MeasureTheory.volume (θ / 2) (θ / 2 + Real.pi / 2) :=
      intervalIntegrable_log_sin
    have hs3 := hbase2.comp_add_left (θ / 2)
    have hs4 := hs3.comp_mul_left (c := (1 : ℝ) / 2)
    have hg2 : IntervalIntegrable
        (fun φ : ℝ => abs (Real.log |Real.sin ((θ + φ) / 2)|))
        MeasureTheory.volume 0 Real.pi := by
      have heq : (fun φ : ℝ => abs (Real.log |Real.sin ((θ + φ) / 2)|))
          = fun φ : ℝ =>
            ‖(Real.log ∘ Real.sin) (θ / 2 + 1 / 2 * φ)‖ := by
        funext φ
        simp only [Function.comp_apply, Real.norm_eq_abs]
        rw [Real.log_abs]
        congr 2
        ring
      rw [heq]
      have := hs4.norm
      simpa using this
    have hsum : IntervalIntegrable bound MeasureTheory.volume 0 Real.pi := by
      rw [hbound_def]
      exact ((intervalIntegrable_const.add hg1).add hg2).mul_const Cw
    rw [hμ]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hsum
  -- pointwise limits
  have hlim : ∀ᵐ φ ∂μ, Filter.Tendsto (fun r => F r φ) l (𝓝 (F 1 φ)) := by
    filter_upwards [hae] with φ hφ
    have hfac : ∀ s : ℝ, Real.sin (s / 2) ≠ 0 →
        Filter.Tendsto (fun r : ℝ => logFactor r s) l (𝓝 (logFactor 1 s)) := by
      intro s hs
      have hinner : Continuous fun r : ℝ =>
          (1 : ℂ) - (r : ℝ) * Complex.exp ((s : ℝ) * Complex.I) := by fun_prop
      have hpos : (0 : ℝ) < ‖(1 : ℂ) - ((1 : ℝ) : ℂ)
          * Complex.exp ((s : ℝ) * Complex.I)‖ := by
        have := abs_sin_half_le_norm 1 s (by norm_num) (le_refl 1)
        have habs : (0 : ℝ) < |Real.sin (s / 2)| := abs_pos.mpr hs
        linarith
      have hcont : ContinuousAt (fun r : ℝ => logFactor r s) 1 := by
        show ContinuousAt (Real.log ∘ fun r : ℝ =>
          ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((s : ℝ) * Complex.I)‖) 1
        exact ContinuousAt.comp
          (f := fun r : ℝ => ‖(1 : ℂ) - (r : ℝ) * Complex.exp ((s : ℝ) * Complex.I)‖)
          (Real.continuousAt_log hpos.ne') (hinner.norm.continuousAt)
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := hfac (θ - φ) hφ.1
    have h2 := hfac (θ + φ) hφ.2
    rw [hF]
    exact ((h1.add h2).mul_const (angularW q φ))
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hmeas hdom hbound_int hlim
  -- the closed-form limit
  have hval_cont : Filter.Tendsto
      (fun r : ℝ => -(Real.pi * (q - 1) * logFactor (r ^ 2 / q) (2 * θ))) l
      (nhds (-(Real.pi * (q - 1) * logFactor (1 / q) (2 * θ)))) := by
    have hinner : Continuous fun r : ℝ =>
        (1 : ℂ) - ((r ^ 2 / q : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ)) * Complex.I) := by
      fun_prop
    have hpos : (0 : ℝ) < ‖(1 : ℂ) - (((1 : ℝ) ^ 2 / q : ℝ) : ℂ)
        * Complex.exp (((2 * θ : ℝ)) * Complex.I)‖ := by
      have h1 : ‖((((1 : ℝ) ^ 2 / q : ℝ)) : ℂ)
          * Complex.exp (((2 * θ : ℝ)) * Complex.I)‖ = 1 / q := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, one_pow, abs_of_pos (by positivity)]
      have h2 := norm_sub_norm_le (1 : ℂ)
        (((((1 : ℝ) ^ 2 / q : ℝ)) : ℂ) * Complex.exp (((2 * θ : ℝ)) * Complex.I))
      rw [norm_one, h1] at h2
      have hq1 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq
      linarith
    have hcont : ContinuousAt (fun r : ℝ => logFactor (r ^ 2 / q) (2 * θ)) 1 := by
      show ContinuousAt (Real.log ∘ fun r : ℝ =>
        ‖(1 : ℂ) - ((r ^ 2 / q : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ)) * Complex.I)‖) 1
      exact ContinuousAt.comp
        (f := fun r : ℝ =>
          ‖(1 : ℂ) - ((r ^ 2 / q : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ)) * Complex.I)‖)
        (Real.continuousAt_log hpos.ne') (hinner.norm.continuousAt)
    have h4 : Filter.Tendsto (fun r : ℝ => logFactor (r ^ 2 / q) (2 * θ)) l
        (nhds (logFactor ((1 : ℝ) ^ 2 / q) (2 * θ))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h3 := (h4.const_mul (Real.pi * (q - 1))).neg
    simpa [one_pow] using h3
  -- the eventual identification with the Abel identity
  have h2 : Filter.Tendsto (fun r : ℝ => ∫ φ, F r φ ∂μ) l
      (nhds (-(Real.pi * (q - 1) * logFactor (1 / q) (2 * θ)))) := by
    refine hval_cont.congr' ?_
    filter_upwards [hwin] with r hr
    have habel := integral_abelL_mul_angularW q θ r hq
      (by linarith [hr.1]) hr.2
    rw [hIoc (fun φ => abelL r θ φ * angularW q φ)] at habel
    rw [hF]
    exact habel.symm
  have hfinal := tendsto_nhds_unique hDCT h2
  rw [hIoc (fun φ => abelL 1 θ φ * angularW q φ)]
  simp only [hF] at hfinal
  exact hfinal

/-! ## Stage 8 — the change of variables and THE THEOREM (Step 1 + assembly) -/

/-- `‖1 − e^{iψ}‖ = 2·|sin(ψ/2)|` — the chord length. -/
theorem norm_one_sub_exp (ψ : ℝ) :
    ‖(1 : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp ((ψ : ℝ) * Complex.I)‖
      = 2 * |Real.sin (ψ / 2)| := by
  have hsq : Complex.normSq ((1 : ℂ) - ((1 : ℝ) : ℂ)
      * Complex.exp ((ψ : ℝ) * Complex.I)) = 4 * Real.sin (ψ / 2) ^ 2 := by
    rw [normSq_one_sub_r_exp, cos_eq_one_sub_two_sin_sq_half ψ]
    ring
  have h1 : ‖(1 : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp ((ψ : ℝ) * Complex.I)‖
      = Real.sqrt (4 * Real.sin (ψ / 2) ^ 2) := by
    rw [← hsq, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h1, show (4 : ℝ) * Real.sin (ψ / 2) ^ 2 = (2 * |Real.sin (ψ / 2)|) ^ 2 by
    rw [mul_pow, sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

/-- **The true kernel** (Step 3's endpoint): off the singular set,
`abelL 1 θ φ = log|2cosθ − 2cosφ|`. -/
theorem abelL_one (θ φ : ℝ) (h1 : Real.sin ((θ - φ) / 2) ≠ 0)
    (h2 : Real.sin ((θ + φ) / 2) ≠ 0) :
    abelL 1 θ φ = Real.log |2 * Real.cos θ - 2 * Real.cos φ| := by
  unfold abelL logFactor
  rw [norm_one_sub_exp (θ - φ), norm_one_sub_exp (θ + φ)]
  have hprod : |2 * Real.cos θ - 2 * Real.cos φ|
      = (2 * |Real.sin ((θ - φ) / 2)|) * (2 * |Real.sin ((θ + φ) / 2)|) := by
    have hcc := Real.cos_sub_cos θ φ
    have : 2 * Real.cos θ - 2 * Real.cos φ
        = -4 * (Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2)) := by
      linarith [hcc]
    rw [this, abs_mul, abs_mul]
    rw [show |(-4 : ℝ)| = 4 by norm_num]
    ring
  rw [hprod, Real.log_mul
    (mul_ne_zero two_ne_zero (abs_ne_zero.mpr h1))
    (mul_ne_zero two_ne_zero (abs_ne_zero.mpr h2))]

/-- The cosine map covers the spectral interval: `2√q·cos` maps
`(0,π)` onto `(−2√q, 2√q)`. -/
theorem image_cos_map (q : ℝ) (hq : 1 < q) :
    (fun φ : ℝ => 2 * Real.sqrt q * Real.cos φ) '' Set.Ioo 0 Real.pi
      = Set.Ioo (-(2 * Real.sqrt q)) (2 * Real.sqrt q) := by
  have hs : (0 : ℝ) < 2 * Real.sqrt q := by positivity
  ext y
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    constructor
    · have : Real.cos Real.pi < Real.cos φ :=
        Real.strictAntiOn_cos ⟨le_of_lt hφ.1, le_of_lt hφ.2⟩
          ⟨Real.pi_pos.le, le_refl _⟩ hφ.2
      rw [Real.cos_pi] at this
      nlinarith
    · have : Real.cos φ < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl _, Real.pi_pos.le⟩
          ⟨le_of_lt hφ.1, le_of_lt hφ.2⟩ hφ.1
      rw [Real.cos_zero] at this
      nlinarith
  · rintro ⟨hy1, hy2⟩
    refine ⟨Real.arccos (y / (2 * Real.sqrt q)), ⟨?_, ?_⟩, ?_⟩
    · exact Real.arccos_pos.mpr (by rw [div_lt_one hs]; exact hy2)
    · exact Real.arccos_lt_pi.mpr (by rw [lt_div_iff₀ hs]; linarith)
    · show 2 * Real.sqrt q * Real.cos (Real.arccos (y / (2 * Real.sqrt q))) = y
      rw [Real.cos_arccos (by rw [le_div_iff₀ hs]; linarith)
        (by rw [div_le_one hs]; linarith)]
      field_simp

/-- The working density is the KM density in angle coordinates
(the `density_identity` in ratio form). -/
theorem angularW_eq (q φ : ℝ) (hq : 1 < q) :
    angularW q φ = 4 * q * (q + 1) * Real.sin φ ^ 2
      / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ)) := by
  have hden := denom_pos q φ hq
  have hid := density_identity q φ
  unfold angularW poissonS
  field_simp
  linarith [hid]

/-- **THE KM LOG-POTENTIAL FORMULA — THE THEOREM.** The statement of
the axiom `km_log_potential_formula`, proved: the log-potential of the
Kesten–McKay measure is the Euler factor. Five steps, all in this
file: angle coordinates (here), the Poisson kernel (Stage 2), the
Abel-regularized log series (Stage 5), orthogonality (Stages 1/3/4/6),
the dominated limit (Stage 7). -/
theorem km_log_potential_formula_proved (q : ℝ) (hq : 1 < q) (θ : ℝ) :
    ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
      Real.log |2 * Real.cos θ - x / Real.sqrt q|
        * ClassicalRH.KestenMcKay.kmDensity q x =
    Real.pi * (q - 1) *
      (Real.log q - (1 / 2) * Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1)) := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hsq : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqne : Real.sqrt q ≠ 0 := hsq.ne'
  have hle : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  -- Step 1: the change of variables x = 2√q·cosφ
  set f : ℝ → ℝ := fun φ => 2 * Real.sqrt q * Real.cos φ with hf
  set g : ℝ → ℝ := fun x =>
    Real.log |2 * Real.cos θ - x / Real.sqrt q|
      * ClassicalRH.KestenMcKay.kmDensity q x with hg
  have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi,
      HasDerivWithinAt f (-(2 * Real.sqrt q) * Real.sin φ) (Set.Ioo 0 Real.pi) φ := by
    intro φ _
    have h := (Real.hasDerivAt_cos φ).const_mul (2 * Real.sqrt q)
    have : 2 * Real.sqrt q * -Real.sin φ = -(2 * Real.sqrt q) * Real.sin φ := by ring
    rw [this] at h
    exact h.hasDerivWithinAt
  have hinj : Set.InjOn f (Set.Ioo 0 Real.pi) := by
    intro a ha b hb hab
    have hcos : Real.cos a = Real.cos b := by
      have h2 : (2 * Real.sqrt q) ≠ 0 := by positivity
      exact mul_left_cancel₀ h2 hab
    exact Real.injOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hcos
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj g
  rw [image_cos_map q hq] at hcov
  -- the axiom's Icc-integral equals the Ioo-integral
  have hIcc : (∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q), g x)
      = ∫ x in Set.Ioo (-(2 * Real.sqrt q)) (2 * Real.sqrt q), g x := by
    rw [show (-2 * Real.sqrt q) = -(2 * Real.sqrt q) by ring]
    exact MeasureTheory.integral_Icc_eq_integral_Ioo
  -- evaluate the pulled-back integrand on (0,π)
  have hpull : Set.EqOn
      (fun φ => |(-(2 * Real.sqrt q) * Real.sin φ)| • g (f φ))
      (fun φ => Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ)
      (Set.Ioo 0 Real.pi) := by
    intro φ hφ
    have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hden := denom_pos q φ hq
    have hxq : f φ / Real.sqrt q = 2 * Real.cos φ := by
      rw [hf]
      field_simp
    have hx4 : 4 * q - (f φ) ^ 2 = 4 * q * Real.sin φ ^ 2 := by
      rw [hf]
      have hpyth := Real.sin_sq_add_cos_sq φ
      have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
      nlinarith [hsqq]
    have hx1 : (q + 1) ^ 2 - (f φ) ^ 2 = q ^ 2 + 1 - 2 * q * Real.cos (2 * φ) := by
      rw [hf]
      have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
      have hc2 := Real.cos_two_mul φ
      nlinarith [hsqq, hc2]
    have hkm : ClassicalRH.KestenMcKay.kmDensity q (f φ)
        = (q + 1) * (2 * Real.sqrt q * Real.sin φ)
          / (q ^ 2 + 1 - 2 * q * Real.cos (2 * φ)) := by
      unfold ClassicalRH.KestenMcKay.kmDensity
      rw [if_pos]
      · rw [hx4, hx1]
        congr 2
        rw [show 4 * q * Real.sin φ ^ 2
            = (2 * Real.sqrt q * Real.sin φ) ^ 2 by
          have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
          nlinarith [hsqq]]
        exact Real.sqrt_sq (by positivity)
      · constructor
        · rw [hx4]; positivity
        · rw [hx1]; exact hden
    simp only [smul_eq_mul, hg]
    rw [hxq, hkm]
    have habs : |(-(2 * Real.sqrt q) * Real.sin φ)| = 2 * Real.sqrt q * Real.sin φ := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt q),
        abs_of_pos hsin]
    rw [habs, angularW_eq q φ hq]
    have hsqq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    field_simp
    ring_nf
    linear_combination (4 * Real.log |Real.cos θ * 2 - Real.cos φ * 2|) * hsqq
  have hset : (∫ φ in Set.Ioo (0 : ℝ) Real.pi,
      |(-(2 * Real.sqrt q) * Real.sin φ)| • g (f φ))
      = ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
        Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hpull
  -- to the interval, then a.e. to the Abel kernel
  have hIoo : (∫ φ in Set.Ioo (0 : ℝ) Real.pi,
      Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ)
      = ∫ φ in (0 : ℝ)..Real.pi,
        Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ := by
    rw [intervalIntegral.integral_of_le hle,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hae_kernel : ∫ φ in (0 : ℝ)..Real.pi,
      Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ
      = ∫ φ in (0 : ℝ)..Real.pi, abelL 1 θ φ * angularW q φ := by
    apply intervalIntegral.integral_congr_ae
    have hnull := singular_set_null θ
    have hae' : ∀ᵐ φ : ℝ ∂MeasureTheory.volume,
        Real.sin ((θ - φ) / 2) ≠ 0 ∧ Real.sin ((θ + φ) / 2) ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      convert hnull using 2
      ext ψ
      simp only [Set.mem_setOf_eq]
      tauto
    filter_upwards [hae'] with φ hφ _
    rw [abelL_one θ φ hφ.1 hφ.2]
  have hlogFactor : logFactor (1 / q) (2 * θ)
      = (1 / 2) * Real.log ((q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) / q ^ 2) := by
    have harg : (0 : ℝ) < q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 := by
      have := denom_pos q θ hq
      linarith
    unfold logFactor
    have hns : Complex.normSq ((1 : ℂ) - ((1 / q : ℝ) : ℂ)
        * Complex.exp (((2 * θ : ℝ)) * Complex.I))
        = (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) / q ^ 2 := by
      rw [normSq_one_sub_r_exp]
      field_simp
    have hnorm : ‖(1 : ℂ) - ((1 / q : ℝ) : ℂ)
        * Complex.exp (((2 * θ : ℝ)) * Complex.I)‖
        = Real.sqrt ((q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) / q ^ 2) := by
      rw [← hns, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm, Real.log_sqrt (le_of_lt (by positivity))]
    ring
  calc (∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q), g x)
      = ∫ x in Set.Ioo (-(2 * Real.sqrt q)) (2 * Real.sqrt q), g x := hIcc
    _ = ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
        |(-(2 * Real.sqrt q) * Real.sin φ)| • g (f φ) := hcov
    _ = ∫ φ in Set.Ioo (0 : ℝ) Real.pi,
        Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ := hset
    _ = ∫ φ in (0 : ℝ)..Real.pi,
        Real.log |2 * Real.cos θ - 2 * Real.cos φ| * angularW q φ := hIoo
    _ = ∫ φ in (0 : ℝ)..Real.pi, abelL 1 θ φ * angularW q φ := hae_kernel
    _ = -(Real.pi * (q - 1) * logFactor (1 / q) (2 * θ)) :=
        integral_abelL_one_mul_angularW q θ hq
    _ = Real.pi * (q - 1) *
        (Real.log q - (1 / 2) * Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1)) := by
        rw [hlogFactor]
        exact (rhs_euler_form q θ hq).symm

/-- **The positivity consumer, on the THEOREM** (the retirement twin of
`km_log_potential_positive`, consuming `km_log_potential_formula_proved`
instead of the axiom — the axiom's sole functional consumer, bypassed). -/
theorem km_log_potential_positive_proved (q : ℝ) (hq : 1 < q) (θ : ℝ)
    (hθ : 1 / (2 * q) < Real.cos (2 * θ)) :
    0 < ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
      Real.log |2 * Real.cos θ - x / Real.sqrt q|
        * ClassicalRH.KestenMcKay.kmDensity q x := by
  rw [km_log_potential_formula_proved q hq θ]
  have hq0 : (0 : ℝ) < q := by linarith
  have h2q : (0 : ℝ) < 2 * q := by linarith
  have hcos : 1 < Real.cos (2 * θ) * (2 * q) := (div_lt_iff₀ h2q).mp hθ
  have harg_pos : (0 : ℝ) < q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 := by
    nlinarith [Real.cos_le_one (2 * θ), sq_nonneg (q - 1)]
  have harg_lt : q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 < q ^ 2 := by nlinarith
  have hlog : Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) < Real.log (q ^ 2) :=
    Real.log_lt_log harg_pos harg_lt
  have hlogq2 : Real.log (q ^ 2) = 2 * Real.log q := by
    rw [Real.log_pow]; push_cast; ring
  apply mul_pos (mul_pos Real.pi_pos (by linarith : (0 : ℝ) < q - 1))
  linarith [hlog, hlogq2]

end ClassicalRH.KMLogPotentialProved