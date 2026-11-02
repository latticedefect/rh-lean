import Mathlib
import Definitions.Def_AlgebraicGeometry_OModulePresheafEulerChar
import Definitions.Def_AlgebraicGeometry_OModulePresheafTensor
import Definitions.Def_AlgebraicGeometry_OModulePresheafOfModules
import Definitions.Def_AlgebraicGeometry_ModulesTensorPow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.coeff_eq_rankAtStalk_mul_coeff_of_forall_eulerChar_twist_tensorPow_eq
    {k : Type u} [Field k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [IsProper π] [IsIntegral V]
    (K : V.OrderedAffineCover) (L : V.Modules)
    (hL : ∀ x : V, ∃ (U : V.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (d : ℕ) (hd : topologicalKrullDim V ≤ d)
    (q : Polynomial ℚ)
    (hq : ∀ m : ℕ, ((OModulePresheaf.ofModules π (L.tensorPow m)).eulerChar K : ℚ) = q.eval (m : ℚ))
    (F : OModulePresheaf π) (hc : F.IsCoherent) (hqc : F.IsQuasicoherent)
    (p : Polynomial ℚ)
    (hp : ∀ m : ℕ, ((F.twist (L.tensorPow m)).eulerChar K : ℚ) = p.eval (m : ℚ))
    (U₀ : V.affineOpens) (𝔭 : PrimeSpectrum Γ(V, U₀.1)) (h𝔭 : 𝔭.asIdeal = ⊥) :
    p.coeff d = (Module.rankAtStalk (R := Γ(V, U₀.1)) (F.obj U₀.1) 𝔭 : ℚ) * q.coeff d := by sorry
