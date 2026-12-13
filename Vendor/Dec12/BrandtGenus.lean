-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: BrandtGenus): the module laid out at Gate A as Plans.Dec12.BrandtGenus, minus the
-- declarations frozen in ['Def_U64_BrandtGenus'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_BrandtGenus
import Definitions.Def_U64_GluedGenus

/-!
# The quaternion genus as a glued genus

The class set of an order `R` in a quaternion algebra `ℍ[ℚ, a, b]` (the FLT tree's `ClassSet`, the double cosets
`B^× \ B̂^× / R̂^×`) with its Brandt matrices (`classSetHeckeMatrix … (primeHeckeSet R p)`) and its class weights
(`classWeight`, `|O_i^×| / 2`) is a `GluedGenus`: `brandtGenus R`. Its gluing operator at `p` is the Brandt matrix
(`heckeAt_brandtGenus`). The record's shtuka, the Čerednik–Drinfeld theorem of the FLT tree, says that at the ramified prime
this matrix is Frobenius on the supersingular places; `ShtukaJoin.lean` applies it to `brandtGenus`.
-/

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.GluedGenus

variable {a b : ℚ}




/-- **The gluing operator of the quaternion genus is the Brandt matrix**: `heckeAt (brandtGenus R) p` is
`classSetHeckeMatrix (R̂^×) (primeHeckeSet R p)` with its entries read in `ℚ` (they are counts, so nothing is lost). On the
proof path it is the step that lets the Čerednik–Drinfeld theorem, stated for the Brandt matrix, speak about the genus. -/
theorem heckeAt_brandtGenus_vendored (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))]
    (p : ℕ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    heckeAt (brandtGenus R) p i j =
      ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j : ℤ) : ℚ) := by
  show ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j).toNat : ℚ) = _
  simp only [classSetHeckeMatrix, heckeKernel, Matrix.of_apply, Int.toNat_natCast, Int.cast_natCast]

/-- The mass of the quaternion genus is `∑ᵢ 1 / classWeight i`, Eichler's mass. -/
theorem mass_brandtGenus_vendored (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] :
    mass (brandtGenus R) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer R),
        1 / ((classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ) : ℚ) := rfl

end RH.GluedGenus

#print axioms RH.GluedGenus.heckeAt_brandtGenus_vendored
#print axioms RH.GluedGenus.mass_brandtGenus_vendored
