-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.QX_eq_zero_sum
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_QX_eq_zero_sum
import Definitions.Def_RH_Tower_DoorCascade
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_ZerosIn
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.CMStrip RH.CMStrip.StripLevel RH.ArgumentPrinciple
variable {Tg : StripTarget}

/-- If Lam has no zero on the boundary of the rectangle [2-X, b] x [-T, T], then QX equals the sum over the zeros of Lam in the rectangle of multiplicity times conj(Phi(conj((rho-1)/i))) times Psi((rho-1)/i). Proof path: CMStrip route (no door) — Q^(X) is the zero sum, sealed Qlevel_eq_zero_sum at a=2-X -/
@[blueprint "thm:rh-doorcascade-qx-eq-zero-sum"]
theorem QX_eq_zero_sum (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc (2 - X) T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    QX L X b T Φ Ψ = ∑ ρ ∈ L.zerosIn (2 - X) b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1) / Complex.I))) * Ψ ((ρ - 1) / Complex.I)) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_QX_eq_zero_sum.solution

end

end RH.DoorCascade
