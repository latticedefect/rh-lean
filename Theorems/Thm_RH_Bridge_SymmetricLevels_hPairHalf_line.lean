-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.SymmetricLevels.hPairHalf_line
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_SymmetricLevels_hPairHalf_line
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

/-- For real `γ`, the pairing at `½ + γ·I` is `conj (Φ γ) · Ψ γ`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the pairing on the critical line. -/
@[blueprint "thm:rh-bridge-symmetriclevels-hpairhalf-line"]
lemma hPairHalf_line (Φ Ψ : ℂ → ℂ) (γ : ℝ) :
    hPairHalf Φ Ψ (1 / 2 + (γ : ℂ) * I) = starRingEnd ℂ (Φ γ) * Ψ γ := by p2m_exact_reverting @P2MW.S_RH_Bridge_SymmetricLevels_hPairHalf_line.solution

end

end RH.Bridge.SymmetricLevels
