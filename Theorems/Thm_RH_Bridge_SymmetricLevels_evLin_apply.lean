-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.SymmetricLevels.evLin_apply
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_SymmetricLevels_evLin_apply
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- The functional `evLin Φ s` sends `u` to `evAt (comb Φ u) s`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — unfolding lemma for the evaluation functionals of the visible zeros. -/
@[blueprint "thm:rh-bridge-symmetriclevels-evlin-apply", simp] lemma evLin_apply (s : ℂ) (u : Fin m → ℂ) : evLin Φ s u = evAt (comb Φ u) s := by p2m_exact_reverting @P2MW.S_RH_Bridge_SymmetricLevels_evLin_apply.solution

end

end RH.Bridge.SymmetricLevels
