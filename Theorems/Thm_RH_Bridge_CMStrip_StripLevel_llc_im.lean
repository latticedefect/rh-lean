-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.CMStrip.StripLevel.llc_im
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_CMStrip_StripLevel_llc_im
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

/-- The imaginary part of the lower-left corner `llc a T` is `−T`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — simp lemma for the corners of the window rectangle of a level. -/
@[blueprint "thm:rh-bridge-cmstrip-striplevel-llc-im", simp] lemma llc_im (a T : ℝ) : (llc a T).im = -T := by p2m_exact_reverting @P2MW.S_RH_Bridge_CMStrip_StripLevel_llc_im.solution

end

end RH.Bridge.CMStrip.StripLevel
