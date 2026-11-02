import Mathlib
import Definitions.Def_WeilConjectures_RiemannRochFLT

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open MonoidWithZeroHom
open WeilConjectures.Bridge
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}

theorem WeilConjectures.Bridge.ell_divEquiv (D : FunctionField.Divisor k K) :
    AlgebraicCurve.ell (divEquiv k K D) = FunctionField.ell k K D := by sorry
