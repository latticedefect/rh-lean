import Mathlib
import FLTPort.Def_Submodule_FiniteAdeleBox
import FLTPort.Def_QuaternionAlgebra_Order
import FLTPort.Def_QuaternionAlgebra_Order_FiniteIdele
import FLTPort.Def_Submodule_LocalBox
import FLTPort.Util
import FLTPort.S_QuaternionAlgebra_IsOrder_mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct Pointwise Quaternion
open IsDedekindDomain NumberField

theorem QuaternionAlgebra.IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
    {a b : ℚ} (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : QuaternionAlgebra.IsOrder Λ)
    (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    u ∈ Submodule.finiteIdeleStabilizer Λ ↔
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        Units.map (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v).toRingHom.toMonoidHom u
          ∈ Submodule.localBoxUnits Λ v := by p2m_exact_reverting @_root_.P2MW.S_QuaternionAlgebra_IsOrder_mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits.solution
