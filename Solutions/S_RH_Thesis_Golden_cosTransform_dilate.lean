-- GENERATED from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.cosTransform_dilate
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenDilation = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Golden_cosTransform_dilate.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

/-- **Stretching a window rescales its cosine transform**: `ĝ_λ(τ) = λ ĝ(λτ)` for `g_λ(w) = g(w/λ)`. -/
theorem _root_.P2MW.S_RH_Thesis_Golden_cosTransform_dilate.solution (g : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (τ : ℝ) :
    cosTransform (fun w => g (w / lam)) τ = lam * cosTransform g (lam * τ) := by
  unfold cosTransform
  have h := Measure.integral_comp_div (fun u : ℝ => g u * Real.cos (lam * τ * u)) lam
  have hfun : (fun w : ℝ => g (w / lam) * Real.cos (τ * w))
      = fun w : ℝ => g (w / lam) * Real.cos (lam * τ * (w / lam)) := by
    funext w; congr 2; field_simp
  rw [hfun, h, abs_of_pos hl, smul_eq_mul]

end RH.Thesis.Golden

end
