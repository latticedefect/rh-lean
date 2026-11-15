-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean@24957b1d (lines 6-380; commit 24957b1d, the door for averages of the sharp error over dilations) :: RH.OneSided.dilReader_rel
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean; laid out at the pin as module Plans.Nov15.DilationDoor = config preamble + lines 6-380 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_dilReader_rel
import Definitions.Def_DilationDoor
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- **The transform of a dilation average.** For a continuous weight `k`, `1 < w < 2`, `Re s > 3`:
`s · (transform of dilAvg) = K(s) · s · (transform of err0) + K(s) − K(0)`, `K = dilMult k w`.
Proof path: Fubini over `x > 1`, `1 < u ≤ w`, and `dilate_transform` for each `u`. -/
@[blueprint "thm:rh-onesided-dilreader-rel"]
theorem dilReader_rel (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) (hw2 : w < 2) {s : ℂ}
    (hs : 3 < s.re) :
    s * tailMellin (dilReader k w) s
      = dilMult k w s * (s * tailMellin (reader 0) s) + (dilMult k w s - dilMult k w 0) := by p2m_exact_reverting @P2MW.S_RH_OneSided_dilReader_rel.solution

end

end RH.OneSided
