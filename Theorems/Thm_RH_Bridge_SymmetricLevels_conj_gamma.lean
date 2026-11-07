-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.SymmetricLevels.conj_gamma
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_SymmetricLevels_conj_gamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real

/-- The conjugate of `(s − ½)/I` is `((1 − conj s) − ½)/I`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — relates the pairing at a zero `s` to evaluation at its partner `1 − conj s`. -/
@[blueprint "thm:rh-bridge-symmetriclevels-conj-gamma"]
lemma conj_gamma (s : ℂ) :
    starRingEnd ℂ ((s - 1 / 2) / I) = ((1 - starRingEnd ℂ s) - 1 / 2) / I := by p2m_exact_reverting @P2MW.S_RH_Bridge_SymmetricLevels_conj_gamma.solution

end

end RH.Bridge.SymmetricLevels
