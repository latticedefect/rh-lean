/-
Quick test (scratch; first run through the Lean MCP's `lean_run_code`): are the identities that way B of `NOTES.md` §8
needs short with Mathlib's convolution?

Way B takes as nearly null windows the cuts of the kernel convolved with one fixed even window `ρ`, and moves `ρ`
across the form. That needs the pole moment of a convolution and the self-adjointness of convolution by an even
function. Both are below, against a function that is only locally integrable on the rough side.

Run from the repository root: lake env lean intake/raw/plans_2026-11-17/real_axis_door/scratch/MolQuick.lean
-/
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm

open MeasureTheory RH.Thesis
open scoped Convolution

/-- The convolution of `ρ` with `f`. -/
noncomputable def mol (ρ f : ℝ → ℝ) : ℝ → ℝ := ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

theorem mol_apply (ρ f : ℝ → ℝ) (w : ℝ) : mol ρ f w = ∫ v, ρ v * f (w - v) := by
  unfold mol
  rw [MeasureTheory.convolution_def]
  rfl

theorem mol_apply_swap (ρ f : ℝ → ℝ) (w : ℝ) : mol ρ f w = ∫ t, f t * ρ (w - t) := by
  unfold mol
  rw [MeasureTheory.convolution_mul_swap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => mul_comm _ _)

theorem mol_apply_even {ρ : ℝ → ℝ} (hρe : ∀ v, ρ (-v) = ρ v) (f : ℝ → ℝ) (w : ℝ) :
    mol ρ f w = ∫ v, ρ v * f (w + v) := by
  rw [mol_apply, ← integral_neg_eq_self (fun v => ρ v * f (w - v))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show ρ (-v) * f (w - -v) = ρ v * f (w + v)
  rw [hρe, sub_neg_eq_add]

/-- The pole moment of a convolution is the product of the pole moments. -/
theorem poleMoment_mol (ρ f : ℝ → ℝ) (hρ : Integrable fun v => ρ v * Real.exp (-v / 2))
    (hf : Integrable fun u => f u * Real.exp (-u / 2)) :
    poleMoment (mol ρ f) = poleMoment ρ * poleMoment f := by
  unfold poleMoment
  have key := MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
    (ν := volume) hρ hf
  rw [ContinuousLinearMap.mul_apply'] at key
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show mol ρ f w * Real.exp (-w / 2) =
    ((fun v => ρ v * Real.exp (-v / 2)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun u => f u * Real.exp (-u / 2)) w
  rw [mol_apply, MeasureTheory.convolution_def, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [ContinuousLinearMap.mul_apply']
  have h : Real.exp (-w / 2) = Real.exp (-v / 2) * Real.exp (-(w - v) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h]; ring

/-- Convolution by an even compactly supported continuous `ρ` is self-adjoint: `∫ (ρ ⋆ g) F = ∫ g (ρ ⋆ F)`, for `g`
continuous with compact support and `F` only locally integrable. -/
theorem mol_adjoint {ρ g F : ℝ → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
    (hρe : ∀ v, ρ (-v) = ρ v) (hgc : Continuous g) (hgs : HasCompactSupport g)
    (hk : LocallyIntegrable (fun x => F (-x)) volume) :
    ∫ w, mol ρ g w * F w = ∫ u, g u * mol ρ F u := by
  set k : ℝ → ℝ := fun x => F (-x) with hkdef
  have hkn : LocallyIntegrable (fun x => ‖k x‖) volume := fun x => (hk x).norm
  have hL : ∀ x y z : ℝ, (ContinuousLinearMap.mul ℝ ℝ) ((ContinuousLinearMap.mul ℝ ℝ) x y) z
      = (ContinuousLinearMap.mul ℝ ℝ) x ((ContinuousLinearMap.mul ℝ ℝ) y z) := fun x y z => by
    simp [mul_assoc]
  have hfg : ∀ᵐ y ∂(volume : Measure ℝ),
      ConvolutionExistsAt g ρ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Filter.Eventually.of_forall (hρs.convolutionExists_right _ hgc.locallyIntegrable hρc)
  have hgk : ∀ᵐ x ∂(volume : Measure ℝ), ConvolutionExistsAt (fun x => ‖ρ x‖) (fun x => ‖k x‖) x
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    Filter.Eventually.of_forall (hρs.norm.convolutionExists_left _ hρc.norm hkn)
  have hfgk : ConvolutionExistsAt (fun x => ‖g x‖)
      ((fun x => ‖ρ x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun x => ‖k x‖) 0
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hgs.norm.convolutionExists_left _ hgc.norm
      (hρs.norm.continuous_convolution_left _ hρc.norm hkn).locallyIntegrable 0
  have assoc := MeasureTheory.convolution_assoc (L := ContinuousLinearMap.mul ℝ ℝ)
    (L₂ := ContinuousLinearMap.mul ℝ ℝ) (L₃ := ContinuousLinearMap.mul ℝ ℝ)
    (L₄ := ContinuousLinearMap.mul ℝ ℝ) (f := g) (g := ρ) (k := k) (μ := volume) (ν := volume)
    (x₀ := 0) hL hgc.aestronglyMeasurable hρc.aestronglyMeasurable hk.aestronglyMeasurable hfg hgk hfgk
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply', zero_sub] at assoc
  have e1 : ∫ w, mol ρ g w * F w = ∫ t, (∫ s, g s * ρ (t - s)) * k (-t) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show mol ρ g t * F t = (∫ s, g s * ρ (t - s)) * F (- -t)
    rw [mol_apply_swap, neg_neg]
  have e2 : ∫ u, g u * mol ρ F u = ∫ s, g s * ∫ u, ρ u * k (-s - u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    show g s * mol ρ F s = g s * ∫ u, ρ u * F (-(-s - u))
    rw [mol_apply_even hρe]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show ρ u * F (s + u) = ρ u * F (-(-s - u))
    congr 2
    ring
  rw [e1, e2]
  exact assoc

#print axioms poleMoment_mol
#print axioms mol_adjoint
