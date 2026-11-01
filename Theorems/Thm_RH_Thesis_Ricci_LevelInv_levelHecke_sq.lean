-- GENERATED statement from intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean@6f42937 (whole file; namespace RH.Thesis.Ricci.LevelInv) :: RH.Thesis.Ricci.LevelInv.levelHecke_sq
-- (intake copy intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean; laid out at the pin as module Plans.Nov01.LevelInvolution = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit19 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_LevelInv_levelHecke_sq
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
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
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.Thesis.Ricci.LevelInv

section
open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open scoped Matrix
variable {a b : ℚ}

/-- **The level Hecke matrix squares to the identity** (`T_level_sq`, over `ℤ`). -/
@[blueprint "thm:thesis-ricci-levelinv-levelhecke-sq"]
theorem levelHecke_sq {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') *
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') = 1 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_LevelInv_levelHecke_sq.solution

end

end RH.Thesis.Ricci.LevelInv
