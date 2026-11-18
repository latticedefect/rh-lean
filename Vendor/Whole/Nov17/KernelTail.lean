-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/KernelTail.lean@01b5e6a04 (whole file, sealed as it is; source sha256 8d89b24e889a07d7a7655ac26ddc729379e9dd48468e7a98854365e6ccbbd2a9): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The tail of the kernel of `ξ` beyond its cut (`NOTES.md` §8, the part of the cuts' near-nullity that does not depend
on how the archimedean pairing against an `L²` function is handled).

`Φ − Φ_X` vanishes on `[−X, X]` and is at most `|Φ|`, so every exponentially weighted `L¹` norm of it is at most
`e^{−bX}` times a weighted norm of `Φ`, for every `b ≥ 0`. Hence the pole moment, the cosine transform and every
integral of the cut against a weight of exponential size are that close to those of the kernel, uniformly. And a unit
`L²` function supported in `[−a, a]` has `L¹` norm at most `a + ½`.

Compiled as a module with the folder's `test.sh` (it imports `KernelLimit` by stem).
-/
import Vendor.Whole.Nov17.KernelLimit

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Xi RH.ConnectWeil RH.EFBridge

/-! ### The tail -/

/-- The kernel minus its cut is at most the kernel in absolute value. -/
theorem abs_sub_xiCut_le (X u : ℝ) : |xiKernel u - xiCut X u| ≤ |xiKernel u| := by
  unfold xiCut
  have h0 := RH.LevelThree.cutoff_nonneg (X + 1) X u
  have h1 := RH.LevelThree.cutoff_le_one (X + 1) X u
  have e : xiKernel u - xiKernel u * RH.LevelThree.cutoff (X + 1) X u
      = xiKernel u * (1 - RH.LevelThree.cutoff (X + 1) X u) := by ring
  rw [e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 - RH.LevelThree.cutoff (X + 1) X u by linarith)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

theorem sub_xiCut_eq_zero {X u : ℝ} (hX : 0 ≤ X) (hu : |u| ≤ X) : xiKernel u - xiCut X u = 0 := by
  rw [xiCut_eq hX hu, sub_self]

/-- **The tail of the kernel beyond its cut is exponentially small in every weighted `L¹` norm**:
`∫ |Φ − Φ_X| e^{c|u|} ≤ e^{−bX} ∫ |Φ| e^{(c+b)|u|}` for every `b ≥ 0`. On the route: the size of everything the cut
loses. -/
theorem xiKernel_tail_le (c : ℝ) {b X : ℝ} (hb : 0 ≤ b) (hX : 0 ≤ X) :
    ∫ u, |xiKernel u - xiCut X u| * Real.exp (c * |u|)
      ≤ Real.exp (-(b * X)) * ∫ u, |xiKernel u| * Real.exp ((c + b) * |u|) := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    ((xiKernel_abs_integrable (c + b)).const_mul _) (Eventually.of_forall fun u => ?_)
  show |xiKernel u - xiCut X u| * Real.exp (c * |u|)
    ≤ Real.exp (-(b * X)) * (|xiKernel u| * Real.exp ((c + b) * |u|))
  by_cases hu : |u| ≤ X
  · rw [sub_xiCut_eq_zero hX hu, abs_zero, zero_mul]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  · have hu' : X < |u| := not_le.mp hu
    have h1 : Real.exp (c * |u|) ≤ Real.exp (-(b * X)) * Real.exp ((c + b) * |u|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h2 := mul_le_mul_of_nonneg_left hu'.le hb
      have e : (c + b) * |u| = c * |u| + b * |u| := by ring
      linarith
    calc |xiKernel u - xiCut X u| * Real.exp (c * |u|)
        ≤ |xiKernel u| * (Real.exp (-(b * X)) * Real.exp ((c + b) * |u|)) :=
          mul_le_mul (abs_sub_xiCut_le X u) h1 (Real.exp_pos _).le (abs_nonneg _)
      _ = Real.exp (-(b * X)) * (|xiKernel u| * Real.exp ((c + b) * |u|)) := by ring

/-- A measurable function under the kernel, against a measurable weight of at most exponential size, is integrable. -/
theorem integrable_mul_of_abs_le_xiKernel {g : ℝ → ℝ} (hg : Measurable g) (hle : ∀ u, |g u| ≤ |xiKernel u|)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {c B : ℝ} (hB : ∀ w, |φ w| ≤ B * Real.exp (c * |w|)) :
    Integrable fun w => g w * φ w := by
  refine Integrable.mono' ((xiKernel_abs_integrable c).const_mul B) (hg.mul hφ).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |g w| * |φ w| ≤ |xiKernel w| * (B * Real.exp (c * |w|)) :=
        mul_le_mul (hle w) (hB w) (abs_nonneg _) (abs_nonneg _)
    _ = B * (|xiKernel w| * Real.exp (c * |w|)) := by ring

/-- **The cut against a weight is as close to the kernel against it as the tail is small**: for a measurable `φ`
with `|φ(w)| ≤ B e^{c|w|}`, `|∫ Φ φ − ∫ Φ_X φ| ≤ B ∫ |Φ − Φ_X| e^{c|u|}`. -/
theorem abs_integral_sub_xiCut_le {φ : ℝ → ℝ} (hφ : Measurable φ) {c B : ℝ}
    (hB : ∀ w, |φ w| ≤ B * Real.exp (c * |w|)) (X : ℝ) :
    |(∫ w, xiKernel w * φ w) - ∫ w, xiCut X w * φ w|
      ≤ B * ∫ u, |xiKernel u - xiCut X u| * Real.exp (c * |u|) := by
  have hI1 : Integrable fun w => xiKernel w * φ w :=
    integrable_mul_of_abs_le_xiKernel xiKernel_measurable (fun _ => le_rfl) hφ hB
  have hI2 : Integrable fun w => xiCut X w * φ w :=
    integrable_mul_of_abs_le_xiKernel (xiCut_measurable X) (abs_xiCut_le X) hφ hB
  have hmd : Measurable fun u => xiKernel u - xiCut X u := xiKernel_measurable.sub (xiCut_measurable X)
  have hIb : Integrable fun u => B * (|xiKernel u - xiCut X u| * Real.exp (c * |u|)) := by
    refine Integrable.const_mul ?_ B
    refine Integrable.mono' (xiKernel_abs_integrable c)
      ((hmd.abs).mul (by fun_prop : Continuous fun u : ℝ => Real.exp (c * |u|)).measurable).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_right (abs_sub_xiCut_le X u) (Real.exp_pos _).le
  have hpt : ∀ w, ‖xiKernel w * φ w - xiCut X w * φ w‖
      ≤ B * (|xiKernel w - xiCut X w| * Real.exp (c * |w|)) := by
    intro w
    have e : xiKernel w * φ w - xiCut X w * φ w = (xiKernel w - xiCut X w) * φ w := by ring
    rw [e, Real.norm_eq_abs, abs_mul]
    calc |xiKernel w - xiCut X w| * |φ w| ≤ |xiKernel w - xiCut X w| * (B * Real.exp (c * |w|)) :=
          mul_le_mul_of_nonneg_left (hB w) (abs_nonneg _)
      _ = B * (|xiKernel w - xiCut X w| * Real.exp (c * |w|)) := by ring
  rw [← integral_sub hI1 hI2]
  have key := norm_integral_le_of_norm_le (f := fun w => xiKernel w * φ w - xiCut X w * φ w) hIb
    (Eventually.of_forall hpt)
  rw [integral_const_mul] at key
  exact key

/-- The pole moments of the kernel and of its cut differ by at most the tail in the weight `e^{|u|/2}`. -/
theorem abs_poleMoment_sub_xiCut_le (X : ℝ) :
    |poleMoment xiKernel - poleMoment (xiCut X)|
      ≤ ∫ u, |xiKernel u - xiCut X u| * Real.exp (1 / 2 * |u|) := by
  have h := abs_integral_sub_xiCut_le (φ := fun w => Real.exp (-w / 2)) (by fun_prop) (c := 1 / 2) (B := 1)
    (fun w => by
      rw [Real.abs_exp, one_mul]
      refine Real.exp_le_exp.mpr ?_
      have := neg_abs_le w
      linarith) X
  rw [one_mul] at h
  exact h

/-- The cosine transforms of the kernel and of its cut differ by at most the tail's `L¹` norm, at every `τ`. -/
theorem abs_cosTransform_sub_xiCut_le (X τ : ℝ) :
    |cosTransform xiKernel τ - cosTransform (xiCut X) τ| ≤ ∫ u, |xiKernel u - xiCut X u| := by
  have h := abs_integral_sub_xiCut_le (φ := fun w => Real.cos (τ * w)) (by fun_prop) (c := 0) (B := 1)
    (fun w => by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact Real.abs_cos_le_one _) X
  simp only [zero_mul, Real.exp_zero, mul_one, one_mul] at h
  unfold cosTransform
  exact h

/-! ### The `L¹` norm of a unit `L²` function in a window -/

/-- A unit `L²` function vanishing outside `[−a, a]` has `∫ |θ| ≤ a + ½`. On the route: the size of an `L²` function
of a level in the bounds that are linear in its `L¹` norm. -/
theorem integral_abs_le_of_unit {θ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hL : MemLp θ 2 volume)
    (hsupp : ∀ w, a < |w| → θ w = 0) (hunit : ∫ w, θ w ^ 2 = 1) : ∫ w, |θ w| ≤ a + 1 / 2 := by
  have hsq : Integrable fun w => θ w ^ 2 := hL.integrable_sq
  have hind : Integrable (Set.indicator (Icc (-a) a) fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hbound : Integrable fun w => (Set.indicator (Icc (-a) a) (fun _ : ℝ => (1 : ℝ)) w + θ w ^ 2) / 2 :=
    (hind.add hsq).div_const 2
  have hpt : ∀ w, |θ w| ≤ (Set.indicator (Icc (-a) a) (fun _ : ℝ => (1 : ℝ)) w + θ w ^ 2) / 2 := by
    intro w
    by_cases hw : w ∈ Icc (-a) a
    · rw [Set.indicator_of_mem hw]
      nlinarith [sq_nonneg (|θ w| - 1), sq_abs (θ w)]
    · have hw' : a < |w| := by
        by_contra hle
        exact hw ⟨by linarith [neg_abs_le w, not_lt.mp hle], by linarith [le_abs_self w, not_lt.mp hle]⟩
      rw [hsupp w hw', Set.indicator_of_notMem hw]
      simp
  calc ∫ w, |θ w| ≤ ∫ w, (Set.indicator (Icc (-a) a) (fun _ : ℝ => (1 : ℝ)) w + θ w ^ 2) / 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _) hbound
          (Eventually.of_forall hpt)
    _ = a + 1 / 2 := by
        have hvol : ∫ _ in Icc (-a) a, (1 : ℝ) = 2 * a := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
        rw [integral_div, integral_add hind hsq, hunit, integral_indicator measurableSet_Icc, hvol]
        ring

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.abs_sub_xiCut_le
#print axioms RH.Connections.NullWindow.sub_xiCut_eq_zero
#print axioms RH.Connections.NullWindow.xiKernel_tail_le
#print axioms RH.Connections.NullWindow.integrable_mul_of_abs_le_xiKernel
#print axioms RH.Connections.NullWindow.abs_integral_sub_xiCut_le
#print axioms RH.Connections.NullWindow.abs_poleMoment_sub_xiCut_le
#print axioms RH.Connections.NullWindow.abs_cosTransform_sub_xiCut_le
#print axioms RH.Connections.NullWindow.integral_abs_le_of_unit
