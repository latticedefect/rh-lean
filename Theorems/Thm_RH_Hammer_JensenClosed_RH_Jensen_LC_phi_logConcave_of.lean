-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.LC.phi_logConcave_of
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_LC_phi_logConcave_of
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.JensenClosed.RH.Jensen.LC

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya
open Filter Topology

/-- If `Phi t > 0` for all `t` and `deriv Phi t < 0` for `t >= 1/100`, then `-deriv Phi t / (t * Phi t)` is monotone on `(0, infinity)`. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — Φ > 0 and Φ' < 0 for t ≥ 1/100 give monotonicity of -Φ'/(tΦ), i.e. log-concavity of Φ(√s), for the degree-2 Jensen polynomials. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-lc-phi-logconcave-of"]
theorem phi_logConcave_of (hpos : ∀ t, 0 < RH.Thesis.Polya.Phi t)
    (hneg : ∀ t, 1 / 100 ≤ t → deriv RH.Thesis.Polya.Phi t < 0) :
    MonotoneOn (fun t => -deriv RH.Thesis.Polya.Phi t / (t * RH.Thesis.Polya.Phi t)) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_LC_phi_logConcave_of.solution

end

end RH.Hammer.JensenClosed.RH.Jensen.LC
