-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.QX_self_nonneg_of_line
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_QX_self_nonneg_of_line
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_ZerosIn
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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

/-- If Lam has no zero on the rectangle boundary and every zero in the rectangle has real part 1, then the multiplicity-weighted sum of normSq (Phi (Im rho)) over the zeros is non-negative. Proof path: CMStrip route (no door) — zeros on the line give Q^(X)>=0, sealed Qlevel_self_re_nonneg.2 at a=2-X -/
@[blueprint "thm:rh-doorcascade-qx-self-nonneg-of-line"]
theorem QX_self_nonneg_of_line (L : StripLevel Tg) {X b T : ℝ} (hab : 2 - X ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc (2 - X) T) (urc b T), L.Lam s ≠ 0) {Φ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ)
    (hline : ∀ ρ ∈ L.zerosIn (2 - X) b T, ρ.re = 1) :
    0 ≤ ∑ ρ ∈ L.zerosIn (2 - X) b T, (analyticOrderNatAt L.Lam ρ : ℝ) * Complex.normSq (Φ (ρ.im : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_QX_self_nonneg_of_line.solution

end

end RH.DoorCascade
