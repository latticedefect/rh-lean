-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.CMStrip.StripLevel.urc_re
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_CMStrip_StripLevel_urc_re
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.CMStrip.StripLevel

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple

/-- The real part of the upper-right corner `urc b T` is `b`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — simp lemma for the corners of the window rectangle of a level. -/
@[blueprint "thm:rh-bridge-cmstrip-striplevel-urc-re", simp] lemma urc_re (b T : ℝ) : (urc b T).re = b := by p2m_exact_reverting @P2MW.S_RH_Bridge_CMStrip_StripLevel_urc_re.solution

end

end RH.Bridge.CMStrip.StripLevel
