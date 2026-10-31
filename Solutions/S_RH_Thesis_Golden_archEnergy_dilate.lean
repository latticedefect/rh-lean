-- GENERATED from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.archEnergy_dilate
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenDilation = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Golden_archEnergy_dilate.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Golden_cosTransform_dilate']; bundles: ['Def_RH_Thesis_Golden'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Golden
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Golden_cosTransform_dilate
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

/-!

On the frozen `RH.Thesis.archKernel` / `cosTransform`, checked through the Lean LSP at the pin (all pure trio):
* `archKernel_mono`: `k(τ) = Re ψ(¼ + iτ/2) − log π` is increasing on `τ ≥ 0` (from the sealed
  `RH.DigammaSeries.hasSum_digamma_of_re_pos`: every series term increases with `τ²`).
* `cosTransform_dilate`: `ĝ(·/λ)(τ) = λ ĝ(λτ)`; `archEnergy_dilate`: `E(g(·/λ)) = λ ∫₀^∞ ĝ(u)² k(u/λ) du`.
* `golden_two_sided`: stretching by `φ` gives `E(g_φ) ≤ φ E(g)`, shrinking by `1/φ` gives `φ⁻¹ E(g) ≤ E(g_{1/φ})`
  (integrability of the three archimedean integrands taken as hypotheses).
For a wide window `g` and its shrunken copy `h = g_{1/φ}` both halves read `E(g) ≤ φ E(h)`; the floor under `E(g)` against
the primes is the open part. Intake (not built).
-/

open Complex MeasureTheory RH.Thesis

namespace RH.Thesis.Golden

/-- **The archimedean energy of a stretched window.** -/
theorem _root_.P2MW.S_RH_Thesis_Golden_archEnergy_dilate.solution (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    archEnergy (fun w => g (w / lam)) = lam * ∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / lam) := by
  unfold archEnergy
  set F : ℝ → ℝ := fun u => cosTransform g u ^ 2 * archKernel (u / lam) with hF
  have h1 : (fun τ => cosTransform (fun w => g (w / lam)) τ ^ 2 * archKernel τ)
      = fun τ => lam ^ 2 * F (lam * τ) := by
    funext τ
    rw [RH.Thesis.Golden.cosTransform_dilate g hl, hF]
    simp only
    rw [show lam * τ / lam = τ by field_simp]
    ring
  have h2 := integral_comp_mul_left_Ioi F 0 hl
  rw [mul_zero, smul_eq_mul] at h2
  rw [h1, integral_const_mul, h2]
  field_simp

end RH.Thesis.Golden

end
