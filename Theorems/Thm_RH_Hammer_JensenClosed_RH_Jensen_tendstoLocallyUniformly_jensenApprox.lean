-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.tendstoLocallyUniformly_jensenApprox
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_tendstoLocallyUniformly_jensenApprox
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- `jensenApprox (k+1)` converges to `xiLine` locally uniformly as `k → ∞`. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic [(∀d≥1, Hyperbolic (jensenPoly d 0)) → RiemannHypothesis]; not in ROUTES; sibling of RH.Thesis.Polya.rh_of_realRooted_near_zero (both via Vendor.Nov01.Polya.rh_of_realRooted_approximants) — J^{d,0}(-z²/d) → Ξ locally uniformly (feeds Vendor rh_of_realRooted_approximants) -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-tendstolocallyuniformly-jensenapprox"]
theorem tendstoLocallyUniformly_jensenApprox :
    TendstoLocallyUniformly (fun k : ℕ => jensenApprox (k + 1)) xiLine atTop := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_tendstoLocallyUniformly_jensenApprox.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
