-- GENERATED statement from intake/raw/plans_2026-11-02/weil_cs/CastelnuovoSeveri.lean@f01645e2 (whole file; commit f01645e2, Castelnuovo-Severi and the Weil bound from the Hodge hypothesis alone; the one owner of HodgeHyp) :: RH.Plans.WeilCS.castelnuovo_severi
-- (intake copy intake/raw/plans_2026-11-02/weil_cs/CastelnuovoSeveri.lean; laid out at the pin as module Plans.Nov02.CastelnuovoSeveri = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WeilCS_castelnuovo_severi
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace RH.WeilCS

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Castelnuovo–Severi** from the Hodge hypothesis: `D² ≤ 2 (D·f₁)(D·f₂)`. -/
@[blueprint "thm:rh-weilcs-castelnuovo-severi"]
theorem castelnuovo_severi {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    {f₁ f₂ : V} (h11 : B f₁ f₁ = 0) (h22 : B f₂ f₂ = 0) (h12 : B f₁ f₂ = 1)
    (hH : HodgeHyp B (f₁ + f₂)) (D : V) :
    B D D ≤ 2 * B D f₁ * B D f₂ := by p2m_exact_reverting @P2MW.S_RH_WeilCS_castelnuovo_severi.solution

end

end RH.WeilCS
