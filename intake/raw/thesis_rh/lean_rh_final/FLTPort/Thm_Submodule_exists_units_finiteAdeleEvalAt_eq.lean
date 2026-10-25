import Mathlib
import FLTPort.Def_QuaternionAlgebra_EichlerOrder
import FLTPort.Def_Submodule_FiniteAdeleBox
import FLTPort.Def_Submodule_LocalBox
import FLTPort.Util
import FLTPort.S_Submodule_exists_units_finiteAdeleEvalAt_eq
set_option synthInstance.maxHeartbeats 400000

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField

theorem Submodule.exists_units_finiteAdeleEvalAt_eq
    {D : Type*} [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (y : ∀ v : HeightOneSpectrum (𝓞 ℚ), (D ⊗[ℚ] v.adicCompletion ℚ)ˣ) :
    ∃ β : (D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ v ∈ S, Submodule.finiteAdeleEvalAt D v (β : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = y v) ∧
      ∀ v ∉ S, Submodule.finiteAdeleEvalAt D v (β : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1 := by p2m_exact_reverting @_root_.P2MW.S_Submodule_exists_units_finiteAdeleEvalAt_eq.solution
