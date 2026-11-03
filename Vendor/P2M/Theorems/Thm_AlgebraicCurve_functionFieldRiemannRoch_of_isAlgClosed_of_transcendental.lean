import Mathlib
import Vendor.P2M.Definitions.Def_AlgebraicCurve_RiemannRochRows
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.functionFieldRiemannRoch_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {x : F} (htr : Transcendental K x)
    (hfd : FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F) :
    AlgebraicCurve.FunctionFieldRiemannRoch K F := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental.solution
