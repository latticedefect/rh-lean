import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.P2M.Definitions.Def_AlgebraicCurve_AdelicIndex
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_exists_weilCanonical_riemannRoch

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem AlgebraicCurve.exists_weilCanonical_riemannRoch
    (K F : Type*) [Field K] [PerfectField K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F) :
    ∃ W : AlgebraicCurve.Divisor K F, ∀ D : AlgebraicCurve.Divisor K F,
      (AlgebraicCurve.ell D : ℤ) - (AlgebraicCurve.ell (W - D) : ℤ) =
        AlgebraicCurve.Divisor.degree D + 1 - (AlgebraicCurve.genusFF K F : ℤ) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_exists_weilCanonical_riemannRoch.solution
