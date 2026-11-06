-- VENDORED from intake/raw/plans_2026-11-05/hammer/StripCS.lean@c7492c41 (whole file; commit c7492c41, autocorrelation bounded by edge-strip mass): the module laid out at Gate A as Plans.Nov05.Hammer.StripCS, minus the
-- declarations frozen in [], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral

-- Intake (not built), 2026-11-05: scratch file work_hammer/StripCS.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Hammer.StripCS; `#print axioms` lines dropped.

namespace RH.Hammer.StripCS

open RH.Thesis MeasureTheory

/-- **Strip Cauchy–Schwarz.** For an even window supported in `[-a, a]` and a shift `t`, the autocorrelation at `t` is at
most the window's mass in the edge strip `E = [t - a, a]`: the only overlap of `g` and `g(· + t)`. -/
theorem autocorr_le_edge_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    |autocorr g t| ≤ ∫ v, Set.indicator (Set.Icc (t - Real.log x / 2) (Real.log x / 2)) (fun v => g v ^ 2) v := by
  set a := Real.log x / 2
  set E := Set.Icc (t - a) a
  set f : ℝ → ℝ := Set.indicator E (fun v => g v ^ 2)
  have hcont : Continuous g := hg.smooth.continuous
  have hsq : Integrable (fun v => g v ^ 2) := by
    have hc : HasCompactSupport (fun v => g v ^ 2) :=
      (RH.Thesis.CC.window_hasCompactSupport hg).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    exact (hcont.pow 2).integrable_of_hasCompactSupport hc
  have hf : Integrable f := hsq.indicator measurableSet_Icc
  have hf0 : ∀ v, 0 ≤ f v := fun v => Set.indicator_nonneg (fun v _ => sq_nonneg (g v)) v
  -- pointwise: |g w g(w+t)| ≤ (f(-w) + f(w+t)) / 2
  have hpt : ∀ w, |g w * g (w + t)| ≤ (f (-w) + f (w + t)) / 2 := by
    intro w
    by_cases h1 : g w = 0
    · simp [h1]; linarith [hf0 (-w), hf0 (w + t)]
    by_cases h2 : g (w + t) = 0
    · simp [h2]; linarith [hf0 (-w), hf0 (w + t)]
    have hw : |w| ≤ a := by by_contra h; exact h1 (hg.support w (lt_of_not_ge h))
    have hwt : |w + t| ≤ a := by by_contra h; exact h2 (hg.support (w + t) (lt_of_not_ge h))
    have hmem1 : -w ∈ E := by
      constructor <;> [skip; skip] <;> cases abs_le.mp hw <;> cases abs_le.mp hwt <;> linarith
    have hmem2 : w + t ∈ E := by
      constructor <;> cases abs_le.mp hw <;> cases abs_le.mp hwt <;> linarith
    have e1 : f (-w) = g w ^ 2 := by simp [f, Set.indicator_of_mem hmem1, hg.even]
    have e2 : f (w + t) = g (w + t) ^ 2 := by simp [f, Set.indicator_of_mem hmem2]
    rw [e1, e2, abs_mul]
    nlinarith [sq_nonneg (|g w| - |g (w + t)|), sq_abs (g w), sq_abs (g (w + t))]
  have hI1 : Integrable (fun w => f (-w)) := hf.comp_neg
  have hI2 : Integrable (fun w => f (w + t)) := hf.comp_add_right t
  have hint : Integrable (fun w => (f (-w) + f (w + t)) / 2) := (hI1.add hI2).div_const 2
  calc |autocorr g t| = |∫ w, g w * g (w + t)| := rfl
    _ ≤ ∫ w, |g w * g (w + t)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, (f (-w) + f (w + t)) / 2 :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _) hint (Filter.Eventually.of_forall hpt)
    _ = ((∫ w, f (-w)) + ∫ w, f (w + t)) / 2 := by rw [integral_div, integral_add hI1 hI2]
    _ = ∫ v, f v := by rw [integral_neg_eq_self f volume, integral_add_right_eq_self f t]; ring

end RH.Hammer.StripCS
