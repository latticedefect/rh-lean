-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean@ccc75e8 (whole file; namespace RH.Thesis.Bridge167; brandt167, frob167 = the frozen RH.Thesis.Ramanujan167 ones by the recorded source patches) :: RH.Thesis.Bridge167.Bridge167.level_eq_frob167
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean; laid out at the pin as module Plans.Nov01.Bridge167 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Bridge167_Bridge167_level_eq_frob167
import Definitions.Def_RH_Thesis_Bridge167
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation

namespace RH.Thesis.Bridge167

section
open scoped Quaternion TensorProduct NumberField Pointwise Matrix
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open RH.Thesis.Ramanujan167
variable {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : Bridge167 S)

/-- **The level involution is `frob167`**, given (i) Hecke commutativity of the level matrix with the 2-Hecke matrix,
and (ii) that the level matrix is not the identity. (Rigidity of the weighted graph `brandt167` is `aut_brandt167`, kernel-checked.) -/
@[blueprint "thm:thesis-bridge167-bridge167-level-eq-frob167"]
theorem Bridge167.level_eq_frob167
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))]
    (hcomm : levelMat (S := S) * twoMat (S := S) = twoMat (S := S) * levelMat (S := S))
    (hne : levelMat (S := S) ≠ 1) :
    ∀ i j, levelMat (S := S) (br.e.symm i) (br.e.symm j) = frob167.permMatrix ℤ i j := by p2m_exact_reverting @P2MW.S_RH_Thesis_Bridge167_Bridge167_level_eq_frob167.solution

end

end RH.Thesis.Bridge167
