-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/TheSwing.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module TheSwing): the module laid out at Gate A as Plans.Nov08.Lvl3TheSwing, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.Fourier.Inversion
import Vendor.Nov08.Lvl3ArchIntegrability
import Vendor.Nov08.Lvl3Assembly
import Vendor.Nov08.Lvl3ExplicitFormulaWindows
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.TheSwing that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/TheSwing.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.TheSwing
open MeasureTheory Filter Topology FourierTransform
/-- **`ĝ²` is integrable on `(0,∞)`.** Continuity handles the bounded band
`(0,1]`; the quadratic decay `|ĝ(τ)| ≤ C/τ²` handles the tail by comparison
with `τ^{-4}`. -/
theorem cosTransform_sq_integrableOn (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := TheProof.cosTransform_sq_decay x hx g hg
  have hC0 : (0 : ℝ) ≤ C := by
    have h1 := hC 1 le_rfl
    have := le_trans (abs_nonneg _) h1
    simpa using this
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 :=
    (TheProof.cosTransform_continuous x hx g hg).pow 2
  have h01 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioc (0 : ℝ) 1) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have h1i : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi (1 : ℝ)) := by
    have h4 : IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' (h4.const_mul (C ^ 2)) (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_of_lt hτ
    have hτ0 : (0 : ℝ) < τ := by linarith
    have habs := hC τ hτ1
    have hsq : cosTransform g τ ^ 2 ≤ (C / τ ^ 2) ^ 2 := by
      have h1 : |cosTransform g τ| ^ 2 ≤ (C / τ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at h1
    have hrpow : τ ^ (-4 : ℝ) = 1 / τ ^ 4 := by
      rw [Real.rpow_neg hτ0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num,
        Real.rpow_natCast]
      simp
    have hval : (C / τ ^ 2) ^ 2 = C ^ 2 * (τ ^ (-4 : ℝ)) := by
      rw [hrpow, div_pow]
      have : τ ^ 4 = (τ ^ 2) ^ 2 := by ring
      rw [this]
      field_simp
    have hnn : 0 ≤ cosTransform g τ ^ 2 := sq_nonneg _
    calc ‖cosTransform g τ ^ 2‖ = cosTransform g τ ^ 2 := by
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      _ ≤ (C / τ ^ 2) ^ 2 := hsq
      _ = C ^ 2 * (τ ^ (-4 : ℝ)) := hval
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
  rw [← hunion]
  exact h01.union h1i
/-- The cosine transform is even in `τ`. -/
theorem cosTransform_neg (g : ℝ → ℝ) (τ : ℝ) : cosTransform g (-τ) = cosTransform g τ := by
  unfold cosTransform
  congr 1
  funext w
  rw [show -τ * w = -(τ * w) from by ring, Real.cos_neg]
open ExplicitFormulaWindows in
/-- **The autocorrelation's transform is the transform's square.** On the
critical line `mellinWindow (autocorr g) = zeroTransform g = (mellinWindow g)²`
(`Assembly.mellinWindow_autocorr_eq`, `ExplicitFormulaWindows.zeroTransform_sq`),
and both ends are real cosine transforms (`mellinWindow_critical`, applied to
`g` at level `x` and to `autocorr g` at level `x²` via
`Assembly.autocorr_isWindow`). -/
theorem cosTransform_autocorr (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (autocorr g) τ = cosTransform g τ ^ 2 := by
  have hA : IsWindow (x ^ 2) (autocorr g) := Assembly.autocorr_isWindow x hx g hg
  have h1 : ((cosTransform (autocorr g) τ : ℝ) : ℂ)
      = mellinWindow (autocorr g) (1 / 2 + (τ : ℂ) * Complex.I) :=
    (ExplicitFormulaWindows.mellinWindow_critical (x ^ 2) (autocorr g) hA τ).symm
  have h2 : mellinWindow (autocorr g) (1 / 2 + (τ : ℂ) * Complex.I)
      = zeroTransform g (1 / 2 + (τ : ℂ) * Complex.I) :=
    Assembly.mellinWindow_autocorr_eq g _
  have h3 : zeroTransform g (1 / 2 + (τ : ℂ) * Complex.I)
      = (mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I)) ^ 2 :=
    ExplicitFormulaWindows.zeroTransform_sq x g hg _
  have h4 : mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I) = ((cosTransform g τ : ℝ) : ℂ) :=
    ExplicitFormulaWindows.mellinWindow_critical x g hg τ
  have h5 : ((cosTransform (autocorr g) τ : ℝ) : ℂ) = (((cosTransform g τ ^ 2 : ℝ)) : ℂ) := by
    rw [h1, h2, h3, h4]; push_cast; ring
  exact_mod_cast h5
/-- **The autocorrelation at the origin is the window's `L²` mass.** -/
theorem autocorr_zero (g : ℝ → ℝ) : autocorr g 0 = ∫ w, g w ^ 2 := by
  unfold autocorr
  congr 1
  funext w
  rw [add_zero]
  ring
/-- `ĝ²` is integrable on the whole line (the `(0,∞)` half plus its mirror). -/
theorem cosTransform_sq_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) := by
  have hIoi := cosTransform_sq_integrableOn x hx g hg
  have hIio : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Iio 0) := by
    have h := hIoi.comp_neg
    simpa [Set.neg_Ioi, cosTransform_neg] using h
  have hIci : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  have huniv : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := by
    ext τ; simp
  rw [← integrableOn_univ, ← huniv]
  exact hIio.union hIci
/-- The window's autocorrelation has compact support, hence is integrable. -/
theorem autocorr_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Integrable (autocorr g) := by
  have hA : IsWindow (x ^ 2) (autocorr g) := Assembly.autocorr_isWindow x hx g hg
  have hx2 : (1 : ℝ) < x ^ 2 := by nlinarith
  have hL : 0 < Real.log (x ^ 2) := Real.log_pos hx2
  have hsupp : HasCompactSupport (autocorr g) := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log (x ^ 2) / 2)) (b := Real.log (x ^ 2) / 2))
      fun w hw => hA.support w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith : w < 0)]; linarith
    · rw [abs_of_pos (by linarith : 0 < w)]; linarith
  exact hA.smooth.continuous.integrable_of_hasCompactSupport hsupp
/-- **The Fourier transform of the window's autocorrelation is `ĝ²`,
rescaled.** Mathlib's `𝓕` at frequency `w` is `mellinWindow` on the critical
line at ordinate `−2πw` (`Real.fourier_real_eq_integral_exp_smul` against
`ExplicitFormulaWindows.mellinWindow_critical`), and there the autocorrelation's
transform is `ĝ²` (`cosTransform_autocorr`). -/
theorem fourier_autocorr (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (w : ℝ) :
    𝓕 (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) w
      = ((cosTransform g (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
  have hA : IsWindow (x ^ 2) (autocorr g) := Assembly.autocorr_isWindow x hx g hg
  have hmw := ExplicitFormulaWindows.mellinWindow_critical (x ^ 2) (autocorr g) hA
    (-(2 * Real.pi * w))
  have hcos : cosTransform (autocorr g) (-(2 * Real.pi * w))
      = cosTransform g (2 * Real.pi * w) ^ 2 := by
    rw [cosTransform_neg]; exact cosTransform_autocorr x hx g hg _
  rw [Real.fourier_real_eq_integral_exp_smul, ← hcos, ← hmw]
  unfold ExplicitFormulaWindows.mellinWindow
  congr 1
  funext v
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring
/-- The transform of the autocorrelation, as a function, in closed form. -/
theorem fourier_autocorr_eq (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (𝓕 fun v : ℝ => ((autocorr g v : ℝ) : ℂ))
      = fun w : ℝ => ((cosTransform g (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) := by
  funext w; exact fourier_autocorr x hx g hg w
/-- Integrability of the transform of the autocorrelation. -/
theorem fourier_autocorr_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Integrable (𝓕 fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) := by
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  rw [fourier_autocorr_eq x hx g hg]
  exact ((cosTransform_sq_integrable x hx g hg).comp_mul_left' hne).ofReal
/-- **Fourier inversion at the origin**, for the window's autocorrelation. -/
theorem integral_fourier_autocorr (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (∫ w : ℝ, (𝓕 fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) w)
      = ((autocorr g 0 : ℝ) : ℂ) := by
  have hA : IsWindow (x ^ 2) (autocorr g) := Assembly.autocorr_isWindow x hx g hg
  have hAint : Integrable (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) :=
    (autocorr_integrable x hx g hg).ofReal
  have hFint := fourier_autocorr_integrable x hx g hg
  have hAcont : Continuous (fun v : ℝ => ((autocorr g v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hA.smooth.continuous
  have hinv := hAint.fourierInv_fourier_eq hFint (v := (0 : ℝ)) hAcont.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, Real.fourier_real_eq_integral_exp_smul] at hinv
  simpa using hinv
/-- The real form of the inversion identity. -/
theorem integral_cosTransform_sq_scaled (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2) = ∫ w, g w ^ 2 := by
  have h := integral_fourier_autocorr x hx g hg
  rw [fourier_autocorr_eq x hx g hg, autocorr_zero g] at h
  rw [show (∫ w : ℝ, ((cosTransform g (2 * Real.pi * w) ^ 2 : ℝ) : ℂ))
      = ((∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2 : ℝ) : ℂ) from integral_complex_ofReal] at h
  exact_mod_cast h
/-- The evenness fold: the full-line mass is twice the `(0,∞)` mass. -/
theorem integral_cosTransform_sq_fold (g : ℝ → ℝ) :
    (∫ τ : ℝ, cosTransform g τ ^ 2) = 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
  have habs : (fun τ : ℝ => cosTransform g τ ^ 2)
      = fun τ : ℝ => (fun t : ℝ => cosTransform g t ^ 2) |τ| := by
    funext τ
    show cosTransform g τ ^ 2 = cosTransform g |τ| ^ 2
    rcases abs_cases τ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, cosTransform_neg]
  conv_lhs => rw [habs]
  exact integral_comp_abs (f := fun t : ℝ => cosTransform g t ^ 2)
/-- **PLANCHEREL FOR `cosTransform` — PROVED.** `∫_{(0,∞)} ĝ(τ)² dτ = π·∫ g(w)² dw`
for every window. Route: Fourier inversion at the single point `0`
(`MeasureTheory.Integrable.fourierInv_fourier_eq`) applied to the window's own
autocorrelation, whose transform is `ĝ²` (`fourier_autocorr`) and whose value
at `0` is `∫ g²` (`autocorr_zero`); then the scaling `τ = 2πw`
(`integral_comp_mul_left`) and the evenness fold (`integral_comp_abs`). -/
theorem window_plancherel (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = Real.pi * ∫ w, g w ^ 2 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hreal := integral_cosTransform_sq_scaled x hx g hg
  have hcm : (∫ w : ℝ, cosTransform g (2 * Real.pi * w) ^ 2)
      = |(2 * Real.pi)⁻¹| • ∫ τ : ℝ, cosTransform g τ ^ 2 :=
    MeasureTheory.Measure.integral_comp_mul_left (fun τ => cosTransform g τ ^ 2) (2 * Real.pi)
  have hne : (2 * Real.pi) ≠ 0 := by positivity
  rw [hcm, integral_cosTransform_sq_fold g,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), smul_eq_mul] at hreal
  field_simp at hreal
  linarith [hreal]
end RiemannHypothesis.TheSwing
