-- GENERATED statement from intake/raw/plans_2026-11-03/horn/Horn.lean@4d851361 (whole file; commit 4d851361, the Horn route: spectral triple, trace data, pile-up, rh_of_hornLimit (Part S is a copy kept because Parts 1-7 use it)) :: RH.Plans.Horn.g0_pos
-- (intake copy intake/raw/plans_2026-11-03/horn/Horn.lean; laid out at the pin as module Plans.Nov03.Horn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Horn_g0_pos
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Horn

section
open Filter Topology MeasureTheory Set
open scoped Real

/-- If h is continuous, nonnegative, integrable and positive at some point, then g0 h > 0. Proof path: rh_of_hornLimit (HornLimit, PositivityDescends and HornBridge together imply RH) — the positivity estimates, with the log n pile-up absorbing the sign, and the equivalence of HornPositivity with positivity of the zeta form on Re s = 1. -/
@[blueprint "thm:rh-horn-g0-pos"]
theorem g0_pos {h : ℝ → ℝ} (hcont : Continuous h) (hnn : ∀ r, 0 ≤ h r) (hi : Integrable h)
    {r0 : ℝ} (hr0 : 0 < h r0) : 0 < g0 h := by p2m_exact_reverting @P2MW.S_RH_Horn_g0_pos.solution

end

end RH.Horn
