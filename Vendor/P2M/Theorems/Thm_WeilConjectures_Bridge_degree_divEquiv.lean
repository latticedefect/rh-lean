import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_RiemannRochFLT
import P2M.Util
import Vendor.P2M.Sol.S_WeilConjectures_Bridge_degree_divEquiv

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open MonoidWithZeroHom
open WeilConjectures.Bridge
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}

theorem WeilConjectures.Bridge.degree_divEquiv (D : FunctionField.Divisor k K) :
    AlgebraicCurve.Divisor.degree (divEquiv k K D) = FunctionField.Divisor.deg k K D := by p2m_exact_reverting @_root_.P2MW.S_WeilConjectures_Bridge_degree_divEquiv.solution
