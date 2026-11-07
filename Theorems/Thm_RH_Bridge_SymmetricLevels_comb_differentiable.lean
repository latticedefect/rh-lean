-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.SymmetricLevels.comb_differentiable
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_SymmetricLevels_comb_differentiable
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Bridge.SymmetricLevels

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel
variable {m : ℕ} (Φ : Fin m → ℂ → ℂ)

/-- If every `Φ i` is entire, so is the combination `comb Φ u = Σ uᵢ Φᵢ`. Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the argument principle applies to the window form on the coefficient space. -/
@[blueprint "thm:rh-bridge-symmetriclevels-comb-differentiable"]
lemma comb_differentiable (hΦ : ∀ i, Differentiable ℂ (Φ i)) (u : Fin m → ℂ) :
    Differentiable ℂ (comb Φ u) := by p2m_exact_reverting @P2MW.S_RH_Bridge_SymmetricLevels_comb_differentiable.solution

end

end RH.Bridge.SymmetricLevels
