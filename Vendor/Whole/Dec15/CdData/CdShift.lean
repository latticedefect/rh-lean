import Vendor.Whole.Dec15.CdData.RamifiedExactly
import Vendor.Whole.Dec14.CdBalance.CdGamma

/-!
# Čerednik–Drinfeld's adelic `π` is the global `j` at `3`, `5`, `7`, unconditionally

`RH.CdBalance.cd_shift_jB` and `cd_shift_jA` say that, for `(−1, −(4m + 3))` and `(−3, −(3m + 2))` definite and
ramified exactly at `p`, the diagonal image of `j` lies in the FLT tree's prime Hecke set at `p`, and the class-set shift
by the FLT tree's adelic `π` is the shift by `j`. Their one hypothesis is `hdef`; `isDefiniteRamifiedExactlyAt_three`,
`_five`, `_seven` discharge it at `Lam1 0` (`p = 3`), `Lam0 1` (`p = 5`) and `Lam1 1` (`p = 7`).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Quaternion TensorProduct
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders RH.CdBalance

namespace RH.CdData

local instance fact_prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance fact_prime_seven' : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- **At `3`** (`Lam1 0` in `(−1, −3)`): the shift by FLT's adelic `π` is the shift by `j`, with no hypothesis. -/
theorem cd_shift_three :
    ∃ γ : (BB 0)ˣ, (γ : BB 0) = jB 0 ∧
      Submodule.finiteIdeleDiagonal (BB 0) γ ∈ primeHeckeSet (Lam1 0) 3 ∧
      ∃ π : (BB 0 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 0) 3 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 0), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 0)) (Submodule.finiteIdeleDiagonal (BB 0) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 0)) π :=
  cd_shift_jB 0 3 (by norm_num) (by convert isDefiniteRamifiedExactlyAt_three using 2; norm_num)

/-- **At `5`** (`Lam0 1` in `(−3, −5)`): the shift by FLT's adelic `π` is the shift by `j`, with no hypothesis. -/
theorem cd_shift_five :
    ∃ γ : (BA 1)ˣ, (γ : BA 1) = jA 1 ∧
      Submodule.finiteIdeleDiagonal (BA 1) γ ∈ primeHeckeSet (Lam0 1) 5 ∧
      ∃ π : (BA 1 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam0 1) 5 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam0 1), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam0 1)) (Submodule.finiteIdeleDiagonal (BA 1) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam0 1)) π :=
  cd_shift_jA 1 5 (by norm_num) (by norm_num) (by convert isDefiniteRamifiedExactlyAt_five using 2; norm_num)

/-- **At `7`** (`Lam1 1` in `(−1, −7)`): the shift by FLT's adelic `π` is the shift by `j`, with no hypothesis. -/
theorem cd_shift_seven :
    ∃ γ : (BB 1)ˣ, (γ : BB 1) = jB 1 ∧
      Submodule.finiteIdeleDiagonal (BB 1) γ ∈ primeHeckeSet (Lam1 1) 7 ∧
      ∃ π : (BB 1 ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 1) 7 = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 1), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 1)) (Submodule.finiteIdeleDiagonal (BB 1) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 1)) π :=
  cd_shift_jB 1 7 (by norm_num) (by convert isDefiniteRamifiedExactlyAt_seven using 2; norm_num)

end RH.CdData
