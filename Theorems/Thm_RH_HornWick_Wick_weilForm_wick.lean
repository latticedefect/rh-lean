-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Wick.weilForm_wick
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Wick_weilForm_wick
import Definitions.Def_RH_Triangle_HornWick
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.HornWick.Wick

section
open scoped Real
open MeasureTheory Set Arch

/-- If the two integrals of ĝ²·contKernel and ĝ²·flipKernel over (0,∞) exist, weilForm x g equals (2·poleMoment² + (1/π)∫ ĝ² contKernel - 2 primeComb) minus (1/π)∫ ĝ² flipKernel. -/
@[blueprint "thm:rh-hornwick-wick-weilform-wick"]
theorem weilForm_wick (x : ℝ) (g : ℝ → ℝ)
    (hc : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * contKernel τ) (Ioi 0))
    (hf : IntegrableOn (fun τ => RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ) (Ioi 0)) :
    RH.Thesis.weilForm x g
      = (2 * RH.Thesis.poleMoment g ^ 2 + (1 / π) * (∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * contKernel τ)
          - 2 * RH.Thesis.primeComb x g)
        - (1 / π) * (∫ τ in Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * flipKernel τ) := by p2m_exact_reverting @P2MW.S_RH_HornWick_Wick_weilForm_wick.solution

end

end RH.HornWick.Wick
