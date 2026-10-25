import Mathlib
import FLTPort.Def_Submodule_FiniteAdeleBox
import FLTPort.Def_Submodule_LocalBox
import FLTPort.Util
import FLTPort.S_Submodule_eq_of_forall_finiteAdeleEvalAt_eq
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct
open IsDedekindDomain NumberField

theorem Submodule.eq_of_forall_finiteAdeleEvalAt_eq
    {D : Type*} [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    (x y : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      Submodule.finiteAdeleEvalAt D v x = Submodule.finiteAdeleEvalAt D v y) :
    x = y := by p2m_exact_reverting @_root_.P2MW.S_Submodule_eq_of_forall_finiteAdeleEvalAt_eq.solution
