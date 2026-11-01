-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.jAUnit_hecke
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_jAUnit_hecke
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_RH_Thesis_Ricci_FLTAtkinLehner
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders
open scoped TensorProduct
open IsDedekindDomain NumberField

@[blueprint "thm:thesis-ricci-fltatkinlehner-jaunit-hecke"]
theorem jAUnit_hecke (m : ℤ) (p : ℕ) (hp : (p : ℤ) = 3 * m + 2) (hpp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (hP : 3 * (m : ℚ) + 2 ≠ 0),
      Submodule.finiteIdeleDiagonal (BA m) (jAUnit m hP) ∈ primeHeckeSet (Lam0 m) p ∧
      Nonempty (HeckeIncidence (Submodule.finiteIdeleStabilizer (Lam0 m)) (primeHeckeSet (Lam0 m) p) 1
        (ClassSet.mk (Submodule.finiteIdeleStabilizer (Lam0 m)) 1)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_jAUnit_hecke.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
