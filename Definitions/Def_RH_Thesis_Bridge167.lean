-- GENERATED definitions from intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean@ccc75e8 (whole file; namespace RH.Thesis.Bridge167; brandt167, frob167 = the frozen RH.Thesis.Ramanujan167 ones by the recorded source patches) :: RH.Thesis.Bridge167.Bridge167, RH.Thesis.Bridge167.levelMat, RH.Thesis.Bridge167.twoMat
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean; laid out at the pin as module Plans.Nov01.Bridge167 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Embedding
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PEquiv
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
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
import Theorems.Thm_RH_Thesis_Ricci_LevelInv_levelHecke_isPerm
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.Thesis.Bridge167

section
open scoped Quaternion TensorProduct NumberField Pointwise Matrix
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ramanujan167

/-- **The unproved bridge.** `S` is a maximal order (Eichler of level 1) in a definite quaternion algebra ramified
exactly at `167` (and `∞`); `e` labels FLT's class set by the 15 supersingular rows; FLT's 2-Hecke matrix is
`brandt167` (convention: entry `(e.symm i, e.symm j) = brandt167 i j`). -/
structure Bridge167 {a b : ℚ} (S : Submodule ℤ ℍ[ℚ, a, b]) where
  hdef : IsDefiniteRamifiedExactlyAt a b 167
  hS : IsEichlerOrder S 1
  e : ClassSet (Submodule.finiteIdeleStabilizer S) ≃ Fin 15
  hT2 : ∀ i j, classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2) (e.symm i) (e.symm j)
    = brandt167 i j

end

end RH.Thesis.Bridge167

namespace RH.Thesis.Bridge167

section
open scoped Quaternion TensorProduct NumberField Pointwise Matrix
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ramanujan167
variable {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : Bridge167 S)

/-- FLT's level (ramified-prime) Hecke matrix at `167`. -/
noncomputable def levelMat : Matrix (ClassSet (Submodule.finiteIdeleStabilizer S))
    (ClassSet (Submodule.finiteIdeleStabilizer S)) ℤ :=
  classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 167)

end

end RH.Thesis.Bridge167

namespace RH.Thesis.Bridge167

section
open scoped Quaternion TensorProduct NumberField Pointwise Matrix
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ramanujan167
variable {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : Bridge167 S)

/-- FLT's 2-Hecke matrix. -/
noncomputable def twoMat : Matrix (ClassSet (Submodule.finiteIdeleStabilizer S))
    (ClassSet (Submodule.finiteIdeleStabilizer S)) ℤ :=
  classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S 2)

end

end RH.Thesis.Bridge167
