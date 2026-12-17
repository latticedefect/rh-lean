import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Plans.Dec12.GluedGenus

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

/-- **The quaternion genus.** For an order `R` of `ℍ[ℚ, a, b]` with finitely many classes: the classes are the class set
of `R`, the weight of class `i` is `classWeight` (half the number of units of its order), the gluing count `nbr p i j` is
the `(i, j)` entry of the Brandt matrix at `p`, and `theta i n` counts the elements of the order of class `i` of reduced
norm `n` (norm `2n` for the trace form). The rank is 2, the dimension of the Galois representations whose traces the
Brandt eigenvalues are. On the proof path it is the genus to which the record's shtuka applies. -/
noncomputable def brandtGenus (R : Submodule ℤ ℍ[ℚ, a, b])
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] : GluedGenus where
  ι := ClassSet (Submodule.finiteIdeleStabilizer R)
  instDecEq := Classical.decEq _
  rank := 2
  aut := fun i => (classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ)
  aut_pos := fun _ => PNat.pos _
  nbr := fun p i j => (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j).toNat
  theta := fun i n => Nat.card {x : ℍ[ℚ, a, b] //
    x ∈ Submodule.conjByFiniteIdele R (Quotient.out i) ∧ nrd x = (n : ℚ)}

/-- **The gluing operator of the quaternion genus is the Brandt matrix**: `heckeAt (brandtGenus R) p` is
`classSetHeckeMatrix (R̂^×) (primeHeckeSet R p)` with its entries read in `ℚ` (they are counts, so nothing is lost). On the
proof path it is the step that lets the Čerednik–Drinfeld theorem, stated for the Brandt matrix, speak about the genus. -/
theorem heckeAt_brandtGenus (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))]
    (p : ℕ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    heckeAt (brandtGenus R) p i j =
      ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j : ℤ) : ℚ) := by
  show ((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer R) (primeHeckeSet R p) i j).toNat : ℚ) = _
  simp only [classSetHeckeMatrix, heckeKernel, Matrix.of_apply, Int.toNat_natCast, Int.cast_natCast]

/-- The mass of the quaternion genus is `∑ᵢ 1 / classWeight i`, Eichler's mass. -/
theorem mass_brandtGenus (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))] :
    mass (brandtGenus R) =
      ∑ i : ClassSet (Submodule.finiteIdeleStabilizer R),
        1 / ((classWeight (Submodule.finiteIdeleStabilizer R) R i : ℕ) : ℚ) := rfl

end RH.GluedGenus

#print axioms RH.GluedGenus.heckeAt_brandtGenus
#print axioms RH.GluedGenus.mass_brandtGenus
