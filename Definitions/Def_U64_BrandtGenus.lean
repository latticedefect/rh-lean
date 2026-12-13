-- GENERATED definitions from intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: BrandtGenus) :: RH.GluedGenus.brandtGenus
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/BrandtGenus.lean; laid out at the pin as module Plans.Dec12.BrandtGenus = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_GluedGenus
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.PNat.Defs
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld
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

end

end RH.GluedGenus
