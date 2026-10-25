/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import RiemannHypothesis.Collapse

/-!
# `RHClose.CosTransformBridge` — the `𝓕` ↔ `cosTransform` bridge, made public

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean corpus
(and Mathlib under it) almost always already contains or has REDUCED what you are about to build.
Search under MATHEMATICAL names; name the corpus file the work stands on; absence claims require an
exhaustive SHOWN search. THE THIRD CORPUS: `ClassicalRH/`, `RiemannHypothesis/`,
`PrimeNumberTheoremAnd/` are corpora under the SAME rule.

`RiemannHypothesis/Collapse.lean:46,66` defines `GC` and proves
`fourier_GC_eq_cosTransform : 𝓕 (GC g) ξ = cosTransform g (2πξ)` — but both are `private`, so nothing
outside that file can use them. Flipping them to `public` would cache-bust `RiemannHypothesis.lean`,
which **154 files import**, i.e. exactly the parallel rebuild that took the machine down on
2026-08-31. So the proof is **copied here verbatim** under public names, which cache-busts nothing.
This file adds no mathematics: it is the same proof, same steps, relicensed into `RHClose/`.

This is the bridge any transform-side sign condition has to cross: Mathlib's Fourier transform is
complex and `ℝ → ℂ`, while this project's `cosTransform g τ = ∫ w, g w * Real.cos (τ * w)` is real. A
proof that `𝓕 ψ ≥ 0` (e.g. the Bochner/self-convolution construction at
`PrimeNumberTheoremAnd/Wiener.lean:3571`) reaches `cosTransform` only through this identity — note the
argument scaling: `𝓕` at `ξ` is `cosTransform` at `2πξ`.
-/

namespace RHClose.CosTransformBridge

open RiemannHypothesis MeasureTheory
open scoped FourierTransform RealInnerProductSpace

variable {x : ℝ} {g : ℝ → ℝ}

/-- The complexification of a real window. Copied from `Collapse.lean:46` (private there). -/
noncomputable def GC (g : ℝ → ℝ) : ℝ → ℂ := fun w => (g w : ℂ)

theorem GC_continuous (hg : IsWindow x g) : Continuous (GC g) :=
  Complex.continuous_ofReal.comp hg.smooth.continuous

/-- **The transform is real-even**: `𝓕(GC g)(ξ) = cosTransform g (2πξ)`.
Copied verbatim from `RiemannHypothesis/Collapse.lean:66` (private there). -/
theorem fourier_GC_eq_cosTransform (hx : 1 < x) (hg : IsWindow x g) (ξ : ℝ) :
    𝓕 (GC g) ξ = (cosTransform g (2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_eq']
  have hgr : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc
      (a := -(Real.log x / 2)) (b := Real.log x / 2)) ?_
    intro w hw
    have habs : Real.log x / 2 < |w| := by
      rcases abs_cases w with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        · simp only [Set.mem_Icc, not_and_or, not_le] at hw
          rcases hw with h | h <;> [skip; skip] <;> rw [h1] <;> linarith
    exact hg.support w habs
  have hpt : ∀ v : ℝ,
      Complex.exp ((↑(-2 * Real.pi * (inner ℝ v ξ : ℝ)) * Complex.I)) • GC g v
        = ((g v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ)
          - Complex.I * ((g v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ) := by
    intro v
    have hinner : (inner ℝ v ξ : ℝ) = v * ξ := by
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, show ((↑(-2 * Real.pi * (v * ξ)) : ℂ) * Complex.I)
        = (↑(-(2 * Real.pi * ξ * v)) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
    simp only [GC, smul_eq_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hpt]
  have hIa : MeasureTheory.Integrable
      (fun v : ℝ => ((g v * Real.cos (2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact Complex.continuous_ofReal.comp (hg.smooth.continuous.mul (by continuity))
    · exact (hgr.mul_right).comp_left (g := Complex.ofReal) rfl
  have hIb : MeasureTheory.Integrable
      (fun v : ℝ => ((g v * Real.sin (2 * Real.pi * ξ * v) : ℝ) : ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact Complex.continuous_ofReal.comp (hg.smooth.continuous.mul (by continuity))
    · exact (hgr.mul_right).comp_left (g := Complex.ofReal) rfl
  have hzero : (∫ v : ℝ, g v * Real.sin (2 * Real.pi * ξ * v)) = 0 := by
    have h1 : (∫ v : ℝ, g v * Real.sin (2 * Real.pi * ξ * v))
        = ∫ v : ℝ, -(g v * Real.sin (2 * Real.pi * ξ * v)) := by
      conv_lhs => rw [← MeasureTheory.integral_neg_eq_self
        (fun v => g v * Real.sin (2 * Real.pi * ξ * v))]
      congr 1
      funext v
      rw [hg.even v, show 2 * Real.pi * ξ * (-v) = -(2 * Real.pi * ξ * v) by ring,
        Real.sin_neg]
      ring
    rw [MeasureTheory.integral_neg] at h1
    linarith
  rw [MeasureTheory.integral_sub hIa (hIb.const_mul Complex.I),
    MeasureTheory.integral_const_mul]
  have hca : (∫ a : ℝ, ((g a * Real.cos (2 * Real.pi * ξ * a) : ℝ) : ℂ))
      = (((∫ a : ℝ, g a * Real.cos (2 * Real.pi * ξ * a)) : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ)
      (f := fun a : ℝ => g a * Real.cos (2 * Real.pi * ξ * a)))
  have hcb : (∫ a : ℝ, ((g a * Real.sin (2 * Real.pi * ξ * a) : ℝ) : ℂ))
      = (((∫ a : ℝ, g a * Real.sin (2 * Real.pi * ξ * a)) : ℝ) : ℂ) := by
    simpa using (integral_ofReal (𝕜 := ℂ)
      (f := fun a : ℝ => g a * Real.sin (2 * Real.pi * ξ * a)))
  rw [hca, hcb, hzero]
  simp [cosTransform]

/-- **The sign transports.** If the complex Fourier transform of `GC g` has nonnegative real part
everywhere, so does `cosTransform g` — the form any Bochner-style construction has to be delivered in. -/
theorem cosTransform_nonneg_of_fourier_nonneg (hx : 1 < x) (hg : IsWindow x g)
    (h : ∀ ξ : ℝ, 0 ≤ (𝓕 (GC g) ξ).re) (τ : ℝ) : 0 ≤ cosTransform g τ := by
  have hξ := h (τ / (2 * Real.pi))
  rw [fourier_GC_eq_cosTransform hx hg] at hξ
  have : 2 * Real.pi * (τ / (2 * Real.pi)) = τ := by
    field_simp [Real.pi_ne_zero]
  rwa [this, Complex.ofReal_re] at hξ

end RHClose.CosTransformBridge
