import Mathlib
import Definitions.Def_WeilConjectures_RiemannRochFLT

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open MonoidWithZeroHom
open WeilConjectures.Bridge
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}

theorem WeilConjectures.Bridge.degree_divEquiv (D : FunctionField.Divisor k K) :
    AlgebraicCurve.Divisor.degree (divEquiv k K D) = FunctionField.Divisor.deg k K D := by sorry
