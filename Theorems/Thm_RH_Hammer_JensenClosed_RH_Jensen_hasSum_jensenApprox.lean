-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.hasSum_jensenApprox
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_hasSum_jensenApprox
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- `jensenApprox d z` is the sum over `j` of `jw d j * γ j * (-z^2)^j`. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — Jensen approximants converge locally uniformly to Ξ; hyperbolic ⇒ RH through Vendor real-zero door -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-hassum-jensenapprox"]
theorem hasSum_jensenApprox (d : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j) (jensenApprox d z) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_hasSum_jensenApprox.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
