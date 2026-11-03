import Vendor.FLT.Definitions.Def_AlgebraicCurve_DivisorPushPull
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_finite_residueField_of_finiteDimensional

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.Place.finite_residueField_of_finiteDimensional {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] (w : Place K F') : Module.Finite (w.restrict F).ResidueField w.ResidueField := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_finite_residueField_of_finiteDimensional.solution
