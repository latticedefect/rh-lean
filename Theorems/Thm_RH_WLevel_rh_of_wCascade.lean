-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.rh_of_wCascade
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WLevel_rh_of_wCascade
import Definitions.Def_RH_Tower_WLevel
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- Any WCascade (rungs of WLevel with isometric, photon-, Fricke- and Hecke-compatible transition maps, exhausting visible windows, and linear maps U with weilForm x g = -B(U g, U g)) yields RiemannHypothesis, via the Hodge hypothesis on each rung and the hub equivalence with photon-free positivity. The statement is conditional on the WCascade data. Proof path: rh_of_wCascade (a WCascade, a directed system of weight-k levels with compatible transition maps, implies RH via the hub equivalences leaf_iff_photonFree and leaf_iff_mathlibRH) — the implication from a cascade of an E8 level, a D16+ level and level 167 to RH. -/
@[blueprint "thm:rh-wlevel-rh-of-wcascade"]
theorem rh_of_wCascade (C : WCascade) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_WLevel_rh_of_wCascade.solution

end

end RH.WLevel
