-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean@0e630d32 (whole file; commit 0e630d32, argument principle gives the zero sum of a level's window form; a level whose ghosted form has no negative plane has its visible zeros on the line) :: RH.Bridge.KappaRH.QΞf_eq_zero_sum_partner
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/KappaRH.lean; laid out at the pin as module Plans.Nov01.BridgeKappaRH = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit45 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_KappaRH_QΞf_eq_zero_sum_partner
import Definitions.Def_RH_Kappa_BridgeKappaRH
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Bridge.KappaRH

noncomputable section
open Filter Topology Complex
open scoped Real
open RH.ArgumentPrinciple RH.Bridge.CMStrip.StripLevel RH.Bridge.SymmetricLevels
variable (f : ℂ → ℂ)

/-- For `f` entire and not identically zero, `a ≤ b`, `0 ≤ T₀`, `f` zero-free on the boundary of the rectangle and `Φ`, `Ψ` entire, the window form `QΞf f a b T₀ Φ Ψ` is the sum over the zeros `ρ` in the rectangle of the order of `f` at `ρ` times `conj (evAt Φ (1 − conj ρ)) · evAt Ψ ρ` (the argument principle). Proof path: riemannHypothesis_of_symmetricLevels (a symmetric tower of levels implies RH) — the window form of a level is the sum over its visible zeros. -/
@[blueprint "thm:rh-bridge-kapparh-q-f-eq-zero-sum-partner"]
theorem QΞf_eq_zero_sum_partner (hent : Differentiable ℂ f) (hne : ∃ s, f s ≠ 0)
    {a b T₀ : ℝ} (hab : a ≤ b) (hT₀ : 0 ≤ T₀)
    (hbd : ∀ s ∈ bdry (llc a T₀) (urc b T₀), f s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QΞf f a b T₀ Φ Ψ =
      ∑ ρ ∈ zerosΞf f hent hne a b T₀, (analyticOrderNatAt f ρ : ℂ) *
        (starRingEnd ℂ (evAt Φ (1 - starRingEnd ℂ ρ)) * evAt Ψ ρ) := by p2m_exact_reverting @P2MW.S_RH_Bridge_KappaRH_QΞf_eq_zero_sum_partner.solution

end

end RH.Bridge.KappaRH
