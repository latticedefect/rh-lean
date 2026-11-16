import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

/-!
The Ramanujan bound for Brandt matrices, stated on the FLT class set of a maximal order: the open input that
Eichler–Shimura (with the Weil conjectures for curves) supplies to the `ramanujan` field of `RH.BrandtTower`.
Open here (`sorry`): Eichler 1954 (Brandt module ≅ weight-2 forms on `Γ₀(q)` as Hecke modules) and Eichler–Shimura
(`T_ℓ = Fr + Ver` on `J₀(q)` mod `ℓ`) with `|α| = √ℓ` for curves.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra Matrix

namespace RHIntake.EichlerShimura

/-- For a maximal order `Λ` of the definite quaternion algebra over `ℚ` ramified exactly at the prime `q`, every
eigenvalue `λ ≠ ℓ + 1` of the Brandt matrix `B(ℓ)` (the class-set Hecke matrix of `primeHeckeSet Λ ℓ`, `ℓ ≠ q`) has
`‖λ‖ ≤ 2√ℓ`. On the proof path: it supplies the `ramanujan` field of a `BrandtTower` built from `Λ`. -/
theorem brandt_ramanujan {a b : ℚ} (q : ℕ) [Fact q.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b q)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
    (v : ClassSet (Submodule.finiteIdeleStabilizer Λ) → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : ((CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ)
        (primeHeckeSet Λ ℓ)).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v)
    (hne : μ ≠ ((ℓ : ℂ) + 1)) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by
  sorry

end RHIntake.EichlerShimura
