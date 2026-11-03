import Vendor.P2M.Definitions.Def_AlgebraicCurve_CurveModel
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_essFiniteType_functionField

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem AlgebraicCurve.essFiniteType_functionField
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [LocallyOfFiniteType c] :
    letI := (baseToFunctionField c).toAlgebra
    Algebra.EssFiniteType K C.functionField := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_essFiniteType_functionField.solution
