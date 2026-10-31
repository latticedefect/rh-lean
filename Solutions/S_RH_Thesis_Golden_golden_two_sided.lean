-- GENERATED from intake/raw/plans_2026-10-31/golden/GoldenDilation.lean@f93f170 (namespace RH.Thesis.Golden) :: RH.Thesis.Golden.golden_two_sided
-- (intake copy intake/raw/plans_2026-10-31/golden/GoldenDilation.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenDilation = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Golden_golden_two_sided.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Golden_archEnergy_dilate', 'RH_Thesis_Golden_archKernel_mono']; bundles: ['Def_RH_Thesis_Golden'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Golden
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Golden_archEnergy_dilate
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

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

/-- **The golden pair.** -/
theorem _root_.P2MW.S_RH_Thesis_Golden_golden_two_sided.solution (g : ℝ → ℝ)
    (hI : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel u) (Set.Ioi 0))
    (hIs : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) (Set.Ioi 0))
    (hIc : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio⁻¹)) (Set.Ioi 0)) :
    archEnergy (fun w => g (w / Real.goldenRatio)) ≤ Real.goldenRatio * archEnergy g ∧
      Real.goldenRatio⁻¹ * archEnergy g ≤ archEnergy (fun w => g (w / Real.goldenRatio⁻¹)) := by
  have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ1 : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  constructor
  · rw [RH.Thesis.Golden.archEnergy_dilate g hφ]
    apply mul_le_mul_of_nonneg_left _ hφ.le
    apply setIntegral_mono_on hIs hI measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact RH.Thesis.Golden.archKernel_mono (div_nonneg hu0 hφ.le) (div_le_self hu0 hφ1)
  · rw [RH.Thesis.Golden.archEnergy_dilate g (inv_pos.mpr hφ)]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hφ).le
    apply setIntegral_mono_on hI hIc measurableSet_Ioi
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply RH.Thesis.Golden.archKernel_mono hu0
    rw [div_inv_eq_mul]
    exact le_mul_of_one_le_right hu0 hφ1

end RH.Thesis.Golden

end
