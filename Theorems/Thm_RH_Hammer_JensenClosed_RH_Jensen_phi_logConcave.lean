-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.Plans.Hammer.JensenClosed.RH.Jensen.phi_logConcave
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_JensenClosed_RH_Jensen_phi_logConcave
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hammer.JensenClosed.RH.Jensen

section
open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-- `PhiLogConcave` holds: `-Phi'(t)/(t Phi(t))` is monotone on `(0, infinity)`, i.e. `log Phi(sqrt s)` is concave. Proof path: rh_of_jensen_hyperbolic (hyperbolicity of jensenPoly d 0 for every d ≥ 1 implies RH) — log Φ(√s) is concave, for the degree-2 Jensen polynomials. -/
@[blueprint "thm:rh-hammer-jensenclosed-rh-jensen-phi-logconcave"]
theorem phi_logConcave : PhiLogConcave := by p2m_exact_reverting @P2MW.S_RH_Hammer_JensenClosed_RH_Jensen_phi_logConcave.solution

end

end RH.Hammer.JensenClosed.RH.Jensen
