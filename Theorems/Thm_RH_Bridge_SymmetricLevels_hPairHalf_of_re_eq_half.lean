-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.SymmetricLevels.hPairHalf_of_re_eq_half
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_SymmetricLevels_hPairHalf_of_re_eq_half
import Definitions.Def_RH_Kappa_BridgeKappaRH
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
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel

/-- If `Re ρ = ½`, the pairing at `ρ` is `conj (Φ (Im ρ)) · Ψ (Im ρ)`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the pairing at a zero on the critical line. -/
@[blueprint "thm:rh-bridge-symmetriclevels-hpairhalf-of-re-eq-half"]
lemma hPairHalf_of_re_eq_half (Φ Ψ : ℂ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    hPairHalf Φ Ψ ρ = starRingEnd ℂ (Φ ρ.im) * Ψ ρ.im := by p2m_exact_reverting @P2MW.S_RH_Bridge_SymmetricLevels_hPairHalf_of_re_eq_half.solution

end

end RH.Bridge.SymmetricLevels
