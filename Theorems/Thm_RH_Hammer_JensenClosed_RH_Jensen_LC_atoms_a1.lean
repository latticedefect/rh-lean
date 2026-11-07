-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.atoms_a1
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_atoms_a1
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- Explicit rational enclosures of `Yv`, `exp (-Yv)` and `Kf` at `17/200`. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — numeric bounds for Φ^(k) at grid points, giving Φ^(6) ≤ 0 on [0,4/25], in the degree-2 log-concavity argument. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-atoms-a1"]
theorem atoms_a1 : (2327340149 / 625000000 : ℝ) ≤ Yv (17 / 200 : ℝ) ∧ Yv (17 / 200 : ℝ) ≤ (18618727119 / 5000000000 : ℝ) ∧ (0.0241433711331729 : ℝ) ≤ Real.exp (-Yv (17 / 200 : ℝ)) ∧ Real.exp (-Yv (17 / 200 : ℝ)) ≤ (1886203105691 / 78125000000000 : ℝ) ∧
    (1172587562021 / 12500000000000 : ℝ) ≤ Kf (17 / 200 : ℝ) ∧ Kf (17 / 200 : ℝ) ≤ (58629466263 / 625000000000 : ℝ) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_atoms_a1.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
