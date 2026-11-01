-- GENERATED statement from intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean@6f42937 (whole file; namespace RH.Thesis.Ricci.LevelInv) :: RH.Thesis.Ricci.LevelInv.levelHecke_isPerm
-- (intake copy intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean; laid out at the pin as module Plans.Nov01.LevelInvolution = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit19 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_LevelInv_levelHecke_isPerm
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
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
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.Thesis.Ricci.LevelInv

section
open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open scoped Matrix
variable {a b : ℚ}

/-- **The level Hecke matrix is the permutation matrix of the involution `[x] ↦ [x π]`** (definite algebra ramified
exactly at `q'`, `S` an Eichler order; `π ∈ primeHeckeSet S q'` is FLT's uniformiser). -/
@[blueprint "thm:thesis-ricci-levelinv-levelhecke-isperm"]
theorem levelHecke_isPerm {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    ∃ π ∈ primeHeckeSet S q', ∃ σ : Equiv.Perm (ClassSet (Submodule.finiteIdeleStabilizer S)),
      (∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        σ (ClassSet.mk (Submodule.finiteIdeleStabilizer S) x) =
          ClassSet.mk (Submodule.finiteIdeleStabilizer S) (x * π)) ∧
      σ * σ = 1 ∧
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') = σ.permMatrix ℤ := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_LevelInv_levelHecke_isPerm.solution

end

end RH.Thesis.Ricci.LevelInv
