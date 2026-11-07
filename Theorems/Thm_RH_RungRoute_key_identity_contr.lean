-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.key_identity_contr
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_key_identity_contr
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.RungRoute

noncomputable section
open Complex
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- For a contraction `W` with defect operator `Dw` (`⟪Dw x, Dw y⟫ = ⟪x, y⟫ − ⟪W x, W y⟫`) and resolvent solutions `x − zWx = v`, `y − wWy = v`: `2⟪v, x⟫ + 2⟪y, v⟫ − 2⟪v, v⟫ = 2(1 − z w̄)⟪y, x⟫ + 2 z w̄ ⟪Dw y, Dw x⟫`. Proof path: the rung route through Lagarias's criterion; the resolvent identity of the contraction door. -/
@[blueprint "thm:rh-rungroute-key-identity-contr"]
theorem key_identity_contr (W Dw : E →L[ℂ] E) (hD : ∀ x y, inner ℂ (Dw x) (Dw y) = inner ℂ x y - inner ℂ (W x) (W y))
    {v x y : E} {z w : ℂ} (hx : x - z • W x = v) (hy : y - w • W y = v) :
    2 * inner ℂ v x + 2 * inner ℂ y v - 2 * inner ℂ v v =
      2 * (1 - z * starRingEnd ℂ w) * inner ℂ y x + 2 * (z * starRingEnd ℂ w) * inner ℂ (Dw y) (Dw x) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_key_identity_contr.solution

end

end RH.RungRoute
