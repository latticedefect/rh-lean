-- VENDORED from intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean@b34eb824 (whole file; commit b34eb824, the Fourier transform of a dilation; even windows commute with the Fourier transform): the module laid out at Gate A as Plans.Nov07.ThetaFourier, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit47. Do not edit; regenerate.
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.Def_RH_Thesis_CC_Skel

/-!
# ThetaFourier: even windows commute with the Fourier transform

Tom: "you could dig one more time see build some lean" (hints register H98, after `SoninFourier.lean`).

Connes–Consani's scaling action of a window `g` on functions of the additive line is the frozen
`RH.Thesis.CC.Skel.theta g ξ x = ∫ g(w) e^{-w/2} ξ(x e^{-w}) dw`. One scaling satisfies
`𝓕 (x ↦ f (x / ρ)) y = ρ · 𝓕 f (ρ y)`, so the Fourier transform turns the scaling by `e^w` into the scaling by `e^{-w}`;
for a window that is even in `w` the two agree after `w ↦ -w`, and `𝓕 (ϑ(g) ξ) = ϑ(g) (𝓕 ξ)`. Hence `ϑ(g)` maps the
Fourier `+1` part of a function to the `+1` part and the `-1` part to the `-1` part (`SoninFourier.isSonin_pm_split`).

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean`.
Checked with the lean-lsp `lean_run_code` at the pin: every theorem below depends on `[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.Thesis.CC.Skel.Fourier

open RH.Thesis.CC.Skel MeasureTheory
open scoped FourierTransform

/-- The Fourier transform of a dilation: for `ρ > 0`, `𝓕 (x ↦ f (x / ρ)) y = ρ • 𝓕 f (ρ y)`. -/
theorem fourier_comp_div_vendored (f : ℝ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    𝓕 (fun x => f (x / ρ)) y = (ρ : ℂ) • 𝓕 f (ρ * y) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := MeasureTheory.Measure.integral_comp_mul_left
    (fun v : ℝ => 𝐞 (-(v * y)) • f (v / ρ)) ρ
  have hρ' : ρ ≠ 0 := hρ.ne'
  have e1 : (fun x : ℝ => 𝐞 (-(ρ * x * y)) • f (ρ * x / ρ)) = fun x => 𝐞 (-(x * (ρ * y))) • f x := by
    funext x; congr 2
    · ring
    · field_simp
  simp only [e1, abs_inv, abs_of_pos hρ] at h
  have hc : (ρ : ℂ) * ((ρ⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hρ')
  rw [h, ← Complex.coe_smul, smul_smul, hc, one_smul]

/-- For a continuous compactly supported `g` and a Schwartz `ξ`, the function
`(w, v) ↦ 𝐞(-v y) • (g(w) e^{-w/2} ξ(v e^{-w}))` is integrable on `ℝ × ℝ`. -/
theorem integrable_theta_kernel_vendored (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (ξ : SchwartzMap ℝ ℂ) (y : ℝ) :
    Integrable (fun p : ℝ × ℝ => 𝐞 (-(p.2 * y)) •
      (((g p.1 * Real.exp (-p.1 / 2) : ℝ) : ℂ) * ξ (p.2 * Real.exp (-p.1)))) (volume.prod volume) := by
  have hcont : Continuous (fun p : ℝ × ℝ => 𝐞 (-(p.2 * y)) •
      (((g p.1 * Real.exp (-p.1 / 2) : ℝ) : ℂ) * ξ (p.2 * Real.exp (-p.1)))) := by
    fun_prop
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  have hnorm : ∀ w v : ℝ, ‖𝐞 (-(v * y)) • (((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (v * Real.exp (-w)))‖
      = |g w * Real.exp (-w / 2)| * ‖ξ (v * Real.exp (-w))‖ := by
    intro w v
    rw [Circle.norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
  · refine Integrable.mono' ((ξ.integrable.comp_mul_right' (Real.exp_pos (-w)).ne').norm.const_mul
      |g w * Real.exp (-w / 2)|) (by fun_prop) (Filter.Eventually.of_forall fun v => (hnorm w v).le)
  · simp_rw [hnorm]
    have hI : ∀ w : ℝ, ∫ v, |g w * Real.exp (-w / 2)| * ‖ξ (v * Real.exp (-w))‖ =
        |g w * Real.exp (-w / 2)| * (Real.exp w * ∫ v, ‖ξ v‖) := by
      intro w
      rw [integral_const_mul]
      congr 1
      rw [MeasureTheory.Measure.integral_comp_mul_right (fun v => ‖ξ v‖), abs_inv,
        abs_of_pos (Real.exp_pos _), Real.exp_neg, inv_inv, smul_eq_mul]
    simp_rw [hI]
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    have : HasCompactSupport (fun w => |g w * Real.exp (-w / 2)|) := by
      apply HasCompactSupport.norm (f := fun w => g w * Real.exp (-w / 2))
      exact hgc.mul_right
    exact this.mul_right

/-- An even, continuous, compactly supported window commutes with the Fourier transform:
`𝓕 (theta g ξ) y = theta g (𝓕 ξ) y` for every Schwartz `ξ`. -/
theorem fourier_theta_vendored (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (heven : ∀ w, g (-w) = g w) (ξ : SchwartzMap ℝ ℂ) (y : ℝ) :
    𝓕 (theta g (ξ : ℝ → ℂ)) y = theta g (𝓕 (ξ : ℝ → ℂ)) y := by
  have hint := integrable_theta_kernel_vendored g hg hgc ξ y
  have s1 : 𝓕 (theta g (ξ : ℝ → ℂ)) y = ∫ v, ∫ w, 𝐞 (-(v * y)) •
      (((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (v * Real.exp (-w))) := by
    rw [Real.fourier_real_eq]
    congr 1; funext v
    simp only [theta, Circle.smul_def, smul_eq_mul]
    exact (integral_const_mul _ _).symm
  have s2 := (integral_integral_swap (f := fun w v => 𝐞 (-(v * y)) •
      (((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (v * Real.exp (-w)))) hint)
  have s3 : ∀ w : ℝ, ∫ v, 𝐞 (-(v * y)) • (((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (v * Real.exp (-w)))
      = ((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ((Real.exp w : ℂ) • 𝓕 (ξ : ℝ → ℂ) (Real.exp w * y)) := by
    intro w
    rw [← fourier_comp_div_vendored (ξ : ℝ → ℂ) (Real.exp_pos w) y, Real.fourier_real_eq, ← integral_const_mul]
    congr 1; funext v
    rw [Real.exp_neg, ← div_eq_mul_inv]
    simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [s1, ← s2]
  simp_rw [s3]
  have hneg := MeasureTheory.Measure.integral_comp_mul_left (fun w : ℝ =>
      ((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ((Real.exp w : ℂ) • 𝓕 (ξ : ℝ → ℂ) (Real.exp w * y))) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
  rw [← hneg]
  simp only [theta]
  congr 1; funext w
  rw [heven w, neg_neg, smul_eq_mul, mul_comm (Real.exp (-w)) y]
  have e : Real.exp (- -w / 2) * Real.exp (-w) = Real.exp (-w / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]; push_cast; ring_nf

/-- An even, continuous, compactly supported window keeps each Fourier sign: if `𝓕 ξ = ε • ξ` then
`𝓕 (theta g ξ) = ε • theta g ξ`. -/
theorem fourier_theta_of_eigen_vendored (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (heven : ∀ w, g (-w) = g w) (ξ : SchwartzMap ℝ ℂ) (ε : ℂ)
    (hξ : 𝓕 (ξ : ℝ → ℂ) = ε • (ξ : ℝ → ℂ)) :
    𝓕 (theta g (ξ : ℝ → ℂ)) = ε • theta g (ξ : ℝ → ℂ) := by
  funext y
  rw [fourier_theta_vendored g hg hgc heven ξ y, hξ, Pi.smul_apply, smul_eq_mul]
  simp only [theta, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; funext w; ring

end RH.Thesis.CC.Skel.Fourier
