import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_exists_constantFieldExtension_of_finite

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u v

theorem AlgebraicCurve.exists_constantFieldExtension_of_finite
    (k : Type u) (F : Type v) [Field k] [Finite k] [Field F] [Algebra k F]
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    (hC : AlgebraicCurve.ConstantsAreBase k F) (r : ℕ) (hr : 0 < r) :
    ∃ (k' : Type u) (F' : Type (max u v)) (_ : Field k') (_ : Finite k') (_ : Field F')
      (_ : Algebra k k') (_ : Algebra k' F') (_ : Algebra k F') (_ : Algebra F F')
      (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F') (_ : FiniteDimensional F F')
      (_ : AlgebraicCurve.IsCurveOver k' F') (_ : Algebra.EssFiniteType k' F'),
      Module.finrank k k' = r ∧
        Algebra.adjoin F (Set.range (algebraMap k' F')) = ⊤ ∧
          AlgebraicCurve.ConstantsAreBase k' F' := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_exists_constantFieldExtension_of_finite.solution
