-- VENDORED from intake/raw/plans_2026-11-07/zq_switch/GoldenStep.lean@865be4ab (whole file, sealed as it is; source sha256 1667adf4386cf2d6286965004f8885fd159fe3f1e31d11cfdf8e3b1d3bd6a410): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Hammer_WidenHammer_weilForm_dilate
import Theorems.Thm_RH_Thesis_Fib_golden_step_of_comb

/-!
# GoldenStep: what the golden step of `golden_step_of_comb` asks

Tom: "you get one gap then it grows", "why its phi^ scaling", "Yes, look for it".

The sealed golden induction (`photonFree_of_golden_induction`: a base level and the step `x ↦ x^φ`) is fed by
`golden_step_of_comb`, whose comparison hypothesis `hcomp` is exactly `weilForm (x^φ) (h(·/φ)) ≥ φ · weilForm x h`: the Weil form
of the window dilated by `φ` is at least `φ` times the form before (`golden_step_gap`, `hcomp_iff`). If that holds for every
level-`x` window, the whole-form Rayleigh quotient `weilForm/‖g‖²` cannot fall from level `x` to level `x^φ`
(`golden_quotient_mono`): the dilation multiplies `‖g‖²` by `φ` too, so "the gap grows by `φ`" in absolute terms is "the gap
does not shrink" per unit mass.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/GoldenStep.lean`.
Checked with `lake env lean` at the pin: every theorem below depends on at most `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory RH.Thesis RH.Thesis.Fib

namespace RH.ZQSwitch.GoldenStep

/-- **The golden step as a difference**: for every `x` and `h`,
`weilForm (x^φ) (h(·/φ)) − φ · weilForm x h = 2φ · (φ M_φ(h)² − M₁(h)² + (1/2π)(∫ ĥ² k(u/φ) − ∫ ĥ² k(u)) + combAt 1 x h − combAt φ (x^φ) h)`. -/
theorem golden_step_gap (x : ℝ) (h : ℝ → ℝ) :
    weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) - Real.goldenRatio * weilForm x h
      = 2 * Real.goldenRatio * (Real.goldenRatio * moment Real.goldenRatio h ^ 2 - moment 1 h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0:ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
          - ∫ u in Set.Ioi (0:ℝ), cosTransform h u ^ 2 * archKernel u)
        + combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h) := by
  have h1 := RH.Hammer.WidenHammer.weilForm_dilate x h (lam := 1) one_pos
  simp only [div_one, one_mul] at h1
  rw [RH.Hammer.WidenHammer.weilForm_dilate (x ^ Real.goldenRatio) h Real.goldenRatio_pos, h1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **`hcomp` is the statement that the golden dilation multiplies the Weil form by at least `φ`.** -/
theorem hcomp_iff (x : ℝ) (h : ℝ → ℝ) :
    (moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h)
      ↔ Real.goldenRatio * weilForm x h ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) := by
  have e := golden_step_gap x h
  have hφ : 0 < 2 * Real.goldenRatio := by have := Real.goldenRatio_pos; linarith
  constructor
  · intro hc
    have : 0 ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) - Real.goldenRatio * weilForm x h := by
      rw [e]; exact mul_nonneg hφ.le (by linarith)
    linarith
  · intro hw
    have h0 : 0 ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) - Real.goldenRatio * weilForm x h := by
      linarith
    rw [e] at h0
    have := (mul_nonneg_iff_of_pos_left hφ).mp h0
    linarith

/-- **If `hcomp` holds for every level-`x` window, the whole-form quotient cannot fall along `x ↦ x^φ`**: a lower bound
`weilForm x h ≥ μ ‖h‖²` on every level-`x` window passes to every level-`x^φ` window with the same `μ`. Every level-`x^φ` window is
`h(·/φ)` for a level-`x` window `h`, and `‖h(·/φ)‖² = φ ‖h‖²`. -/
theorem golden_quotient_mono {x : ℝ} (hx : 1 < x) (μ : ℝ)
    (hbase : ∀ h, IsWindow x h → μ * (∫ w, h w ^ 2) ≤ weilForm x h)
    (hstep : ∀ h, IsWindow x h →
      moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h) :
    ∀ g, IsWindow (x ^ Real.goldenRatio) g → μ * (∫ w, g w ^ 2) ≤ weilForm (x ^ Real.goldenRatio) g := by
  intro g hg
  have hφ := Real.goldenRatio_pos
  set h : ℝ → ℝ := fun w => g (Real.goldenRatio * w) with hhdef
  have hlog : Real.log (x ^ Real.goldenRatio) = Real.goldenRatio * Real.log x :=
    Real.log_rpow (by linarith) _
  have hh : IsWindow x h := by
    refine ⟨hg.smooth.comp (contDiff_const.mul contDiff_id), fun w => ?_, fun w hw => ?_⟩
    · simp only [hhdef, mul_neg, hg.even]
    · simp only [hhdef]
      refine hg.support _ ?_
      rw [hlog, abs_mul, abs_of_pos hφ]
      nlinarith
  have hgh : g = fun w => h (w / Real.goldenRatio) := by
    funext w; simp only [hhdef]; rw [mul_div_cancel₀ _ hφ.ne']
  have hnorm : (∫ w, g w ^ 2) = Real.goldenRatio * ∫ w, h w ^ 2 := by
    rw [hgh]
    have := Measure.integral_comp_div (fun w => h w ^ 2) Real.goldenRatio
    rw [this, abs_of_pos hφ, smul_eq_mul]
  have hw := (hcomp_iff x h).mp (hstep h hh)
  rw [hnorm, hgh]
  have hb := hbase h hh
  nlinarith [mul_le_mul_of_nonneg_left hb hφ.le]

end RH.ZQSwitch.GoldenStep
