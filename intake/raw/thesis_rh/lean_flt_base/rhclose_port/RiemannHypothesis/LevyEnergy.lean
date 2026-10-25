/-
# LevyEnergy — the archimedean term as a Lévy jump energy, and the Weil form as a
# ground-state problem

2026-09-01 (`proof.md` 2026-09-01a/c, instrument 255; write-up
`stability_band_1_to_299.md` §2). The exact rewrite

    (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ = k(0)·‖g‖² + Σ_{n≥0} ∫₀^∞ 2e^{−(2n+½)u} (‖g‖² − A_g(u)) du,

every summand nonnegative, and its consequence

    W_x(g) = 2M₀(g)² + E(g) + C_x(g) + (k(0) − 2S_x)·‖g‖²

with `E` the archimedean jump energy, `C_x = Σ_{n≤x} 2Λ(n)n^{−½}(‖g‖² − A_g(log n)) ≥ 0`
the prime jump energy and `S_x = Σ_{n≤x} Λ(n)n^{−½}`. Stability at level `x` is
the ground-state bound `2M₀² + E + C_x ≥ (2S_x − k(0))‖g‖²`.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** In-house: `ArchKernel.lean`
(`digamma_eq_neg_gamma_add_tail_series`, the Euler series — the kernel
series below is its real part; `zof`/`tail_summable` there are private,
so summability is re-proved in eight lines), `TheSwing.lean`
(`window_plancherel`, `fourier_autocorr_eq`, `fourier_autocorr_integrable`,
`autocorr_integrable`, `cosTransform_neg`, `cosTransform_sq_integrableOn` —
reused; the point-`0` inversion `integral_fourier_autocorr` is generalized
here to a real shift), `Collapse.lean` (`autocorr_eq_spectral` at
`log n`, private machinery — not reusable, re-derived from TheSwing's
public transform of the autocorrelation), `ArchIntegrability.lean`
(`TheProof.arch_integrable`). Mathlib: `integral_exp_mul_Ioi`,
`integral_exp_mul_complex_Ioi`, `integrableOn_exp_mul_Ioi`,
`integrableOn_exp_mul_complex_Ioi` (the Laplace transform of `1 − cos`),
`Integrable.mul_prod` + `integral_integral_swap` (Fubini),
`integral_tsum` + `ENNReal.ofReal_tsum_of_nonneg` (Σ/∫ interchange),
`Complex.re_tsum`, `Complex.exp_re`. Corpus: `lean_rh_final/SpherePacking/`
searched for `Levy`, `jump`, `Dirichlet form`, `1 - Real.cos` — nothing
(its Laplace files are the d24 magic-function contour asymptotics);
confirmed absence, terms shown.

## What is proved (pure trio)

* `autocorr_eq_spectral_real` — Wiener–Khinchin at a real shift:
  `A_g(u) = (1/π)∫₀^∞ ĝ² cos(τu)`.
* `archKernel_series` — `k(τ) = k(0) + Σ_n termK n τ`, `termK n τ =
  1/(n+¼) − (n+¼)/((n+¼)² + τ²/4) ≥ 0`.
* `termK_eq_integral` — `termK n τ = ∫₀^∞ 2e^{−(2n+½)u}(1 − cos τu) du`.
* `pairing_term` — `(1/π)∫ ĝ²·termK n = ∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`.
* `arch_eq_levy` — the identity (★); `levyTerm_nonneg`; `arch_ge_k0`.
* `weilForm_eq_ground_state` — the ground-state form of the Weil form.
-/
import RiemannHypothesis.TheSwing
import RiemannHypothesis.ArchIntegrability

namespace RiemannHypothesis.LevyEnergy

open MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace ArithmeticFunction

/-! ## Part I — Wiener–Khinchin at a real shift -/

/-- Fourier inversion of the window's autocorrelation at the point `u`:
`∫ ĝ(2πw)² cos(2πwu) dw = A_g(u)`. Generalizes `TheSwing.integral_fourier_autocorr`
(the case `u = 0`). -/
theorem integral_cosTransform_sq_cos_scaled (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (u : ℝ) :
    (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = autocorr g u := by
  have hA : IsWindow (x ^ 2) (autocorr g) := Assembly.autocorr_isWindow x hx g hg
  have hAint : Integrable (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) :=
    (TheSwing.autocorr_integrable x hx g hg).ofReal
  have hFint := TheSwing.fourier_autocorr_integrable x hx g hg
  have hAcont : Continuous (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hA.smooth.continuous
  have hinv : 𝓕⁻ (𝓕 (fun v : ℝ => ((autocorr g v : ℝ) : ℂ))) u = ((autocorr g u : ℝ) : ℂ) :=
    hAint.fourierInv_fourier_eq hFint hAcont.continuousAt
  set h : ℝ → ℝ := fun ξ => cosTransform g (2 * Real.pi * ξ) ^ 2 with hhdef
  have hhC : (fun ξ : ℝ => ((h ξ : ℝ) : ℂ)) = 𝓕 (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) := by
    rw [TheSwing.fourier_autocorr_eq x hx g hg]
  have hh_even : ∀ v, h (-v) = h v := by
    intro v
    simp only [hhdef]
    rw [show 2 * Real.pi * (-v) = -(2 * Real.pi * v) by ring, TheSwing.cosTransform_neg]
  have hhi : Integrable h := by
    have := TheSwing.cosTransform_sq_integrable x hx g hg
    have hne : (2 * Real.pi) ≠ 0 := by positivity
    exact this.comp_mul_left' hne
  have hIcos : Integrable (fun v : ℝ => ((h v * Real.cos (2 * Real.pi * v * u) : ℝ) : ℂ)) := by
    have hmul : Integrable (fun v : ℝ => Real.cos (2 * Real.pi * v * u) * h v) := by
      refine Integrable.bdd_mul (c := 1) hhi ?_ ?_
      · exact (by fun_prop : Continuous fun v : ℝ => Real.cos (2 * Real.pi * v * u)).aestronglyMeasurable
      · filter_upwards with v
        simpa using Real.abs_cos_le_one (2 * Real.pi * v * u)
    exact (hmul.congr (Filter.Eventually.of_forall fun v => mul_comm _ _)).ofReal
  have hIsin : Integrable (fun v : ℝ => ((h v * Real.sin (2 * Real.pi * v * u) : ℝ) : ℂ)) := by
    have hmul : Integrable (fun v : ℝ => Real.sin (2 * Real.pi * v * u) * h v) := by
      refine Integrable.bdd_mul (c := 1) hhi ?_ ?_
      · exact (by fun_prop : Continuous fun v : ℝ => Real.sin (2 * Real.pi * v * u)).aestronglyMeasurable
      · filter_upwards with v
        simpa using Real.abs_sin_le_one (2 * Real.pi * v * u)
    exact (hmul.congr (Filter.Eventually.of_forall fun v => mul_comm _ _)).ofReal
  have hsin_zero : (∫ v : ℝ, h v * Real.sin (2 * Real.pi * v * u)) = 0 := by
    have h1 : (∫ v : ℝ, h v * Real.sin (2 * Real.pi * v * u))
        = ∫ v : ℝ, -(h v * Real.sin (2 * Real.pi * v * u)) := by
      conv_lhs => rw [← MeasureTheory.integral_neg_eq_self
        (fun v : ℝ => h v * Real.sin (2 * Real.pi * v * u))]
      congr 1
      funext v
      rw [hh_even v, show 2 * Real.pi * (-v) * u = -(2 * Real.pi * v * u) by ring, Real.sin_neg]
      ring
    rw [MeasureTheory.integral_neg] at h1
    linarith
  -- the inverse transform at `u`, as the cosine integral (Collapse's pattern, shift `u`)
  have hinv_cos : 𝓕⁻ (𝓕 (fun v : ℝ => ((autocorr g v : ℝ) : ℂ))) u
      = ((∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * u) : ℝ) : ℂ) := by
    rw [← hhC, Real.fourierInv_eq]
    have hpt : ∀ ξ : ℝ,
        𝐞 (inner ℝ ξ u) • ((h ξ : ℂ))
          = ((h ξ * Real.cos (2 * Real.pi * ξ * u) : ℝ) : ℂ)
            + Complex.I * ((h ξ * Real.sin (2 * Real.pi * ξ * u) : ℝ) : ℂ) := by
      intro ξ
      have hinner : (inner ℝ ξ u : ℝ) = ξ * u := by
        simp [RCLike.inner_apply, mul_comm]
      rw [Circle.smul_def, Real.fourierChar_apply, hinner]
      rw [show ((2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I
          = (↑(2 * Real.pi * ξ * u) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp only [smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    simp_rw [hpt]
    rw [MeasureTheory.integral_add hIcos (hIsin.const_mul Complex.I),
      MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
      hsin_zero]
    simp
  have hmain : (∫ ξ : ℝ, h ξ * Real.cos (2 * Real.pi * ξ * u)) = autocorr g u := by
    exact_mod_cast hinv_cos.symm.trans hinv
  exact hmain

/-- **Wiener–Khinchin at a real shift**: `A_g(u) = (1/π)∫₀^∞ ĝ(τ)² cos(τu) dτ`.
`Collapse.autocorr_eq_spectral` is the instance `u = log n`. -/
theorem autocorr_eq_spectral_real (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (u : ℝ) :
    autocorr g u = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * Real.cos (τ * u) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hreal := integral_cosTransform_sq_cos_scaled x hx g hg u
  set F : ℝ → ℝ := fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u) with hFdef
  have hcm : (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 * Real.cos (2 * Real.pi * w * u))
      = ∫ w : ℝ, F (2 * Real.pi * w) := by
    congr 1
  have hscale : (∫ w : ℝ, F (2 * Real.pi * w)) = |(2 * Real.pi)⁻¹| • ∫ τ : ℝ, F τ :=
    MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)
  have hF_even : ∀ τ, F (-τ) = F τ := by
    intro τ
    simp only [hFdef]
    rw [TheSwing.cosTransform_neg, show -τ * u = -(τ * u) by ring, Real.cos_neg]
  have hfold : (∫ τ : ℝ, F τ) = 2 * ∫ τ in Set.Ioi (0 : ℝ), F τ := by
    have habs : (fun τ : ℝ => F τ) = fun τ : ℝ => F |τ| := by
      funext τ
      rcases abs_cases τ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, hF_even]
    conv_lhs => rw [habs]
    exact integral_comp_abs (f := F)
  rw [hcm, hscale, hfold, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹),
    smul_eq_mul] at hreal
  rw [← hreal]
  field_simp

/-- `‖g‖² − A_g(u) = ½‖g(·+u) − g‖² ≥ 0`. -/
theorem sq_sub_autocorr_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (u : ℝ) :
    0 ≤ (∫ w, g w ^ 2) - autocorr g u := by
  have hgc : Continuous g := hg.smooth.continuous
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
      fun w hw => hg.support w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith [Real.log_pos hx] : w < 0)]; linarith
    · rw [abs_of_pos (by linarith [Real.log_pos hx] : 0 < w)]; linarith
  have hsq : HasCompactSupport (fun w => g w ^ 2) :=
    hsupp.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h2 : Integrable (fun w => g w ^ 2) := (hgc.pow 2).integrable_of_hasCompactSupport hsq
  have h2s : Integrable (fun w => g (w + u) ^ 2) := by
    have := h2.comp_add_right u
    simpa using this
  have hcross : Integrable (fun w => g w * g (w + u)) := by
    exact (hgc.mul (hgc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hshift : (∫ w, g (w + u) ^ 2) = ∫ w, g w ^ 2 :=
    MeasureTheory.integral_add_right_eq_self (fun w => g w ^ 2) u
  have hsq : (∫ w, (g (w + u) - g w) ^ 2) = 2 * (∫ w, g w ^ 2) - 2 * autocorr g u := by
    have hexp : (fun w => (g (w + u) - g w) ^ 2)
        = fun w => g (w + u) ^ 2 + g w ^ 2 - 2 * (g w * g (w + u)) := by
      funext w; ring
    have hsum : Integrable (fun w => g (w + u) ^ 2 + g w ^ 2) := h2s.add h2
    rw [hexp, MeasureTheory.integral_sub hsum (hcross.const_mul 2),
      MeasureTheory.integral_add h2s h2, MeasureTheory.integral_const_mul, hshift]
    unfold autocorr
    ring
  have hnn : 0 ≤ ∫ w, (g (w + u) - g w) ^ 2 := integral_nonneg fun w => sq_nonneg _
  linarith

/-! ## Part II — the archimedean kernel as a series of Lorentzian tails -/

/-- The `n`-th Lorentzian tail: `1/(n+¼) − (n+¼)/((n+¼)² + (τ/2)²)`. -/
noncomputable def termK (n : ℕ) (τ : ℝ) : ℝ :=
  1 / ((n : ℝ) + 1 / 4) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)

theorem termK_nonneg (n : ℕ) (τ : ℝ) : 0 ≤ termK n τ := by
  unfold termK
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp]
  nlinarith [sq_nonneg (τ / 2)]

theorem termK_continuous (n : ℕ) : Continuous (termK n) := by
  unfold termK
  have hp : ∀ τ : ℝ, ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 ≠ 0 := fun τ => by positivity
  exact continuous_const.sub (continuous_const.div (by fun_prop) hp)

/-- The Euler-series tail is summable on the line `Re z = ¼` (norm bound `4‖z−1‖/(n+1)²`). -/
theorem summable_tail (z : ℂ) (hz : z.re = 1 / 4) :
    Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) := by
  have hbase : Summable (fun n : ℕ => 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2.mul_left (4 * ‖z - 1‖)
  refine Summable.of_norm_bounded hbase (fun n => ?_)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hzn : z + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hz] at this
    linarith
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have hid : ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹ = (z - 1) / (((n : ℂ) + 1) * (z + n)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_mul]
  have hden1 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hlow : ((n : ℝ) + 1) / 4 ≤ ‖z + (n : ℂ)‖ := by
    have hre : (z + (n : ℂ)).re = 1 / 4 + n := by simp [hz]
    have := Complex.re_le_norm (z + (n : ℂ))
    rw [hre] at this
    linarith
  rw [hden1]
  calc ‖z - 1‖ / (((n : ℝ) + 1) * ‖z + (n : ℂ)‖)
      ≤ ‖z - 1‖ / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 4)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = 4 * ‖z - 1‖ / ((n : ℝ) + 1) ^ 2 := by field_simp

/-- The real part of the tail term on `Re z = ¼`, `Im z = τ/2`. -/
theorem re_inv_tail (τ : ℝ) (n : ℕ) :
    ((1 / 4 + (τ : ℂ) / 2 * Complex.I + n)⁻¹).re
      = ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  have hre : (1 / 4 + (τ : ℂ) / 2 * Complex.I + n).re = (n : ℝ) + 1 / 4 := by simp; ring
  have him : (1 / 4 + (τ : ℂ) / 2 * Complex.I + n).im = τ / 2 := by simp
  rw [hre, him]
  ring

/-- The real Euler tail `1/(n+1) − (n+¼)/((n+¼)² + (σ/2)²)` is summable. -/
theorem summable_realTail (σ : ℝ) : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)
    - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (σ / 2) ^ 2)) := by
  have hzre : (1 / 4 + (σ : ℂ) / 2 * Complex.I).re = 1 / 4 := by simp
  refine ((Complex.hasSum_re (summable_tail _ hzre).hasSum).summable).congr (fun n => ?_)
  rw [Complex.sub_re, re_inv_tail σ n]
  congr 1
  rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
    Complex.ofReal_re, one_div]

theorem lorentz_zero (n : ℕ) : ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2)
    = 1 / ((n : ℝ) + 1 / 4) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  field_simp
  ring

theorem summable_termK (τ : ℝ) : Summable (fun n : ℕ => termK n τ) := by
  refine ((summable_realTail τ).sub (summable_realTail 0)).congr (fun n => ?_)
  show (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2))
      - (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2))
      = termK n τ
  rw [lorentz_zero n]
  unfold termK
  ring

/-- **The kernel series**: `k(τ) = k(0) + Σ_n termK n τ`. -/
theorem archKernel_series (τ : ℝ) : archKernel τ = archKernel 0 + ∑' n : ℕ, termK n τ := by
  -- the real Euler series at a general point of the line
  have key : ∀ σ : ℝ, archKernel σ = -Real.eulerMascheroniConstant - Real.log Real.pi
      + ∑' n : ℕ, (1 / ((n : ℝ) + 1)
          - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (σ / 2) ^ 2)) := by
    intro σ
    set z : ℂ := 1 / 4 + (σ : ℂ) / 2 * Complex.I with hzdef
    have hzre : z.re = 1 / 4 := by simp [hzdef]
    have hzpos : 0 < z.re := by rw [hzre]; norm_num
    have hsum := summable_tail z hzre
    have harch : archKernel σ = (Complex.digamma z).re - Real.log Real.pi := rfl
    rw [harch, ArchKernel.digamma_eq_neg_gamma_add_tail_series hzpos, Complex.add_re,
      Complex.re_tsum hsum,
      show (-(Real.eulerMascheroniConstant : ℂ)).re = -Real.eulerMascheroniConstant by simp]
    have hterm : ∀ n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹).re
        = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (σ / 2) ^ 2) := by
      intro n
      rw [Complex.sub_re, hzdef, re_inv_tail σ n]
      congr 1
      rw [show ((n : ℂ) + 1) = ((((n : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
        Complex.ofReal_re, one_div]
    rw [tsum_congr hterm]
    ring
  have hpt : ∀ n : ℕ, 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)
      = (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2))
        + termK n τ := by
    intro n
    rw [lorentz_zero n]
    unfold termK
    ring
  have hdiff : (∑' n : ℕ, (1 / ((n : ℝ) + 1)
      - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2)))
      = (∑' n : ℕ, (1 / ((n : ℝ) + 1)
          - ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + ((0 : ℝ) / 2) ^ 2)))
        + ∑' n : ℕ, termK n τ := by
    rw [tsum_congr hpt]
    exact (summable_realTail 0).tsum_add (summable_termK τ)
  rw [key τ, key 0, hdiff]
  ring

/-! ## Part III — the Lorentzian tail is the Laplace transform of `1 − cos` -/

/-- `∫₀^∞ e^{−bu} du = 1/b`. -/
theorem integral_exp_neg_Ioi (b : ℝ) (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u)) = 1 / b := by
  have := integral_exp_mul_Ioi (a := -b) (by linarith) 0
  rw [this]
  simp

/-- `∫₀^∞ e^{−bu} cos(τu) du = b/(b² + τ²)`. -/
theorem integral_exp_neg_cos_Ioi (b τ : ℝ) (hb : 0 < b) :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u) * Real.cos (τ * u)) = b / (b ^ 2 + τ ^ 2) := by
  have hare : (-(b : ℂ) + (τ : ℂ) * Complex.I).re < 0 := by simp; linarith
  have hint := integrableOn_exp_mul_complex_Ioi hare 0
  have hval := integral_exp_mul_complex_Ioi hare 0
  have hpt : ∀ u : ℝ, (Complex.exp ((-(b : ℂ) + (τ : ℂ) * Complex.I) * u)).re
      = Real.exp (-b * u) * Real.cos (τ * u) := by
    intro u
    rw [Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, sub_self, neg_zero]
  have hre := integral_re hint
  rw [hval] at hre
  simp only [RCLike.re_to_complex] at hre
  simp_rw [hpt] at hre
  rw [hre]
  have hnorm : Complex.normSq (-(b : ℂ) + (τ : ℂ) * Complex.I) = b ^ 2 + τ ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [Complex.div_re, hnorm]
  simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add,
    sub_self, neg_zero]
  ring

/-- **The Lorentzian tail as a Laplace transform**:
`termK n τ = ∫₀^∞ 2e^{−(2n+½)u}(1 − cos τu) du`. -/
theorem termK_eq_integral (n : ℕ) (τ : ℝ) :
    termK n τ = ∫ u in Set.Ioi (0 : ℝ),
      2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * (1 - Real.cos (τ * u)) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hI1 : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hI2 : IntegrableOn (fun u : ℝ => Real.exp (-b * u) * Real.cos (τ * u)) (Set.Ioi 0) := by
    have hmul : IntegrableOn (fun u : ℝ => Real.cos (τ * u) * Real.exp (-b * u)) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1) hI1 ?_ ?_
      · exact (by fun_prop : Continuous fun u : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
      · filter_upwards with u
        simpa using Real.abs_cos_le_one (τ * u)
    exact hmul.congr (Filter.Eventually.of_forall fun u => mul_comm _ _)
  have hsplit : (∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-b * u) * (1 - Real.cos (τ * u)))
      = 2 * ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u))
          - ∫ u in Set.Ioi (0 : ℝ), Real.exp (-b * u) * Real.cos (τ * u)) := by
    rw [← MeasureTheory.integral_sub hI1 hI2, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [hsplit, integral_exp_neg_Ioi b hb, integral_exp_neg_cos_Ioi b τ hb]
  unfold termK
  rw [hbdef]
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  field_simp
  ring

/-! ## Part IV — pairing a tail with `ĝ²` -/

/-- **Pairing**: `(1/π)∫₀^∞ ĝ(τ)² termK n τ dτ = ∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
theorem pairing_term (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (n : ℕ) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ u in Set.Ioi (0 : ℝ),
          2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u) := by
  set b : ℝ := 2 * (n : ℝ) + 1 / 2 with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hgc : Continuous (fun τ => cosTransform g τ ^ 2) :=
    (TheProof.cosTransform_continuous x hx g hg).pow 2
  have hexp : IntegrableOn (fun u : ℝ => Real.exp (-b * u)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  -- the joint integrand and its majorant
  set F : ℝ → ℝ → ℝ := fun τ u =>
    cosTransform g τ ^ 2 * (2 * Real.exp (-b * u) * (1 - Real.cos (τ * u))) with hFdef
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ
  have hprod : Integrable (fun z : ℝ × ℝ => (4 * cosTransform g z.1 ^ 2) * Real.exp (-b * z.2))
      (μ.prod μ) := (hg2.const_mul 4).mul_prod hexp
  have hFint : Integrable (Function.uncurry F) (μ.prod μ) := by
    refine hprod.mono' ?_ ?_
    · have hc : Continuous (Function.uncurry F) := by
        have hc1 : Continuous (fun z : ℝ × ℝ => cosTransform g z.1) :=
          (TheProof.cosTransform_continuous x hx g hg).comp continuous_fst
        have hc2 : Continuous (fun z : ℝ × ℝ => Real.exp (-b * z.2)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_snd)
        have hc3 : Continuous (fun z : ℝ × ℝ => Real.cos (z.1 * z.2)) :=
          Real.continuous_cos.comp (continuous_fst.mul continuous_snd)
        simp only [hFdef]
        exact (hc1.pow 2).mul ((continuous_const.mul hc2).mul (continuous_const.sub hc3))
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      simp only [Function.uncurry, hFdef]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.exp (-b * z.2))]
      have h1 : |1 - Real.cos (z.1 * z.2)| ≤ 2 := by
        have := Real.abs_cos_le_one (z.1 * z.2)
        rw [abs_le] at this ⊢
        constructor <;> linarith
      have h2 : 0 ≤ cosTransform g z.1 ^ 2 * (2 * Real.exp (-b * z.2)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  -- the τ-side value: (1/π)∫ĝ²·termK = (1/π)∫_τ ∫_u F
  have hτ : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      = ∫ τ, ∫ u, F τ u ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [termK_eq_integral n τ, ← MeasureTheory.integral_const_mul]
  -- swap
  have hswap : (∫ τ, ∫ u, F τ u ∂μ ∂μ) = ∫ u, ∫ τ, F τ u ∂μ ∂μ :=
    MeasureTheory.integral_integral_swap hFint
  -- the inner τ-integral at fixed u
  have hinner : ∀ u : ℝ, (∫ τ, F τ u ∂μ)
      = 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)) := by
    intro u
    have hcos : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * u)) (Set.Ioi 0) := by
      have hmul : IntegrableOn (fun τ => Real.cos (τ * u) * cosTransform g τ ^ 2) (Set.Ioi 0) := by
        refine Integrable.bdd_mul (c := 1) hg2 ?_ ?_
        · exact (by fun_prop : Continuous fun τ : ℝ => Real.cos (τ * u)).aestronglyMeasurable.restrict
        · filter_upwards with τ
          simpa using Real.abs_cos_le_one (τ * u)
      exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
    have hpl := TheSwing.window_plancherel x hx g hg
    have hwk := autocorr_eq_spectral_real x hx g hg u
    have hpt : (fun τ => F τ u) = fun τ => (2 * Real.exp (-b * u))
        * (cosTransform g τ ^ 2 - cosTransform g τ ^ 2 * Real.cos (τ * u)) := by
      funext τ; simp only [hFdef]; ring
    rw [hpt, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hg2 hcos, hpl]
    have hwk' : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * u))
        = Real.pi * autocorr g u := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hwk, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    rw [hwk']
    ring
  rw [hτ, hswap]
  simp_rw [hinner]
  rw [show (fun u : ℝ => 2 * Real.exp (-b * u) * (Real.pi * ((∫ w, g w ^ 2) - autocorr g u)))
      = fun u : ℝ => Real.pi * (2 * Real.exp (-b * u) * ((∫ w, g w ^ 2) - autocorr g u)) by
      funext u; ring]
  rw [MeasureTheory.integral_const_mul]
  field_simp

/-! ## Part V — the identity (★) and the ground-state form -/

/-- The `n`-th Lévy term of a window: `∫₀^∞ 2e^{−(2n+½)u}(‖g‖² − A_g(u)) du`. -/
noncomputable def levyTerm (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-(2 * (n : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)

/-- **The archimedean jump energy** `E(g) = Σ_n levyTerm g n`. -/
noncomputable def levyEnergy (g : ℝ → ℝ) : ℝ := ∑' n : ℕ, levyTerm g n

theorem levyTerm_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (n : ℕ) :
    0 ≤ levyTerm g n := by
  unfold levyTerm
  refine setIntegral_nonneg measurableSet_Ioi fun u _ => ?_
  have := sq_sub_autocorr_nonneg x hx g hg u
  positivity

/-- **(★) The archimedean term is `k(0)‖g‖²` plus the Lévy jump energy.** -/
theorem arch_eq_levy (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ w, g w ^ 2) + levyEnergy g := by
  have hk := TheProof.arch_integrable x hx g hg
  have hg2 := TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hgc : Continuous (fun τ => cosTransform g τ ^ 2) :=
    (TheProof.cosTransform_continuous x hx g hg).pow 2
  have hpl := TheSwing.window_plancherel x hx g hg
  -- ĝ²·(k − k(0)) is integrable and nonnegative-termwise summable
  have hdiff : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0))
      (Set.Ioi 0) := by
    refine (hk.sub (hg2.const_mul (archKernel 0))).congr (Filter.Eventually.of_forall fun τ => ?_)
    simp only [Pi.sub_apply]; ring
  have hterm_int : ∀ n : ℕ, IntegrableOn (fun τ => cosTransform g τ ^ 2 * termK n τ) (Set.Ioi 0) := by
    intro n
    have hbd : ∀ τ : ℝ, termK n τ ≤ 1 / ((n : ℝ) + 1 / 4) := by
      intro τ
      unfold termK
      have : 0 ≤ ((n : ℝ) + 1 / 4) / (((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2) := by positivity
      linarith
    have hmul : IntegrableOn (fun τ => termK n τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := 1 / ((n : ℝ) + 1 / 4)) hg2
        (termK_continuous n).aestronglyMeasurable.restrict ?_
      filter_upwards with τ
      rw [Real.norm_eq_abs, abs_of_nonneg (termK_nonneg n τ)]
      exact hbd τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  -- partial sums of the integrals are bounded by ∫ ĝ²(k − k(0))
  have hpartial : ∀ N : ℕ, (∑ n ∈ Finset.range N,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
    intro N
    rw [← MeasureTheory.integral_finset_sum _ (fun n _ => hterm_int n)]
    refine setIntegral_mono_on (integrable_finset_sum _ (fun n _ => hterm_int n)) hdiff
      measurableSet_Ioi fun τ _ => ?_
    rw [archKernel_series τ, add_sub_cancel_left, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact (summable_termK τ).sum_le_tsum (Finset.range N) (fun n _ => termK_nonneg n τ)
  have hsumInt : Summable (fun n : ℕ =>
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) :=
    summable_of_sum_range_le
      (fun n => setIntegral_nonneg measurableSet_Ioi fun τ _ =>
        mul_nonneg (sq_nonneg _) (termK_nonneg n τ)) hpartial
  -- the interchange Σ∫ = ∫Σ (nonnegative terms: `integral_tsum` with the ENNReal budget)
  have hnn : ∀ n : ℕ, ∀ τ : ℝ, 0 ≤ cosTransform g τ ^ 2 * termK n τ :=
    fun n τ => mul_nonneg (sq_nonneg _) (termK_nonneg n τ)
  have hinter : (∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
      = ∑' n : ℕ, ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    refine MeasureTheory.integral_tsum (fun n => (hterm_int n).aestronglyMeasurable) ?_
    have heq : ∀ n : ℕ, (∫⁻ τ in Set.Ioi (0 : ℝ), ‖cosTransform g τ ^ 2 * termK n τ‖ₑ)
        = ENNReal.ofReal (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ) := by
      intro n
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hterm_int n)
        (Filter.Eventually.of_forall (hnn n))]
      refine lintegral_congr fun τ => ?_
      rw [Real.enorm_eq_ofReal (hnn n τ)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi
      fun τ _ => hnn n τ) hsumInt]
    exact ENNReal.ofReal_ne_top
  -- assemble
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = archKernel 0 * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi (0 : ℝ), ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
    have hpt : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernel τ
        = archKernel 0 * cosTransform g τ ^ 2
          + ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ := by
      intro τ
      rw [archKernel_series τ, mul_add, ← tsum_mul_left]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun τ _ => hpt τ,
      MeasureTheory.integral_add (hg2.const_mul _) ?_, MeasureTheory.integral_const_mul]
    · have : (fun τ => ∑' n : ℕ, cosTransform g τ ^ 2 * termK n τ)
          = fun τ => cosTransform g τ ^ 2 * (archKernel τ - archKernel 0) := by
        funext τ
        rw [archKernel_series τ, add_sub_cancel_left, tsum_mul_left]
      rw [this]
      exact hdiff
  rw [hsplit, hinter, hpl]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hE : levyEnergy g = (1 / Real.pi) * ∑' n : ℕ,
      ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * termK n τ := by
    unfold levyEnergy levyTerm
    rw [← tsum_mul_left]
    exact tsum_congr fun n => (pairing_term x hx g hg n).symm
  rw [hE]
  field_simp

/-- The archimedean term is bounded below by `k(0)‖g‖²` (the jump energy is nonnegative). -/
theorem arch_ge_k0 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    archKernel 0 * (∫ w, g w ^ 2)
      ≤ (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ) := by
  rw [arch_eq_levy x hx g hg]
  have : 0 ≤ levyEnergy g := tsum_nonneg fun n => levyTerm_nonneg x hx g hg n
  linarith

/-- The prime jump energy `C_x(g) = Σ_{n≤x} 2Λ(n)n^{−½}(‖g‖² − A_g(log n))`. -/
noncomputable def combEnergy (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, 2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g w ^ 2) - autocorr g (Real.log (n : ℝ)))

/-- The comb mass `S_x = Σ_{n≤x} Λ(n) n^{−½}`. -/
noncomputable def combMass (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)

theorem combEnergy_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    0 ≤ combEnergy x g := by
  unfold combEnergy
  refine Finset.sum_nonneg fun n _ => ?_
  have h1 : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have h2 := sq_sub_autocorr_nonneg x hx g hg (Real.log (n : ℝ))
  positivity

/-- **The ground-state form of the Weil form**:
`W_x(g) = 2M₀² + E(g) + C_x(g) + (k(0) − 2S_x)‖g‖²`. Stability at level `x` is the
bound `2M₀² + E + C_x ≥ (2S_x − k(0))‖g‖²` on every window. -/
theorem weilForm_eq_ground_state (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + levyEnergy g + combEnergy x g
      + (archKernel 0 - 2 * combMass x) * (∫ w, g w ^ 2) := by
  unfold weilForm
  rw [arch_eq_levy x hx g hg]
  unfold primeComb combEnergy combMass
  have key : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      2 * (Λ n / Real.sqrt (n : ℝ)) * ((∫ w, g w ^ 2) - autocorr g (Real.log (n : ℝ)))
      = (2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ)) * (∫ w, g w ^ 2)
        - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [key]
  ring

end RiemannHypothesis.LevyEnergy
