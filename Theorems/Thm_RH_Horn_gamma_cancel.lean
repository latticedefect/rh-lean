-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.gamma_cancel
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_gamma_cancel
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- For integrable h with h·reDigammaHalf and h·contDensityZeta integrable, ∫ h·ellDensity + ∫ h·(contDensityGamma + contDensityZeta) = -g0 h · log(2π²) + zetaPart h. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the continuous measure of PSL2(Z), the cancellation of the Gamma parts, and the regularised zeta limit pairing. -/
@[blueprint "thm:rh-horn-gamma-cancel"]
theorem gamma_cancel (h : ℝ → ℝ) (hi : Integrable h)
    (hψ : Integrable (fun r => h r * reDigammaHalf r)) (hz : Integrable (fun r => h r * contDensityZeta r)) :
    (∫ r, h r * ellDensity r) + (∫ r, h r * (contDensityGamma r + contDensityZeta r))
      = -(g0 h) * Real.log (2 * π ^ 2) + zetaPart h := by p2m_exact_reverting @P2MW.S_RH_Horn_gamma_cancel.solution

end

end RH.Horn
