-- GENERATED statement from intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean@ccc75e8 (whole file; namespace RH.Thesis.Bridge167; brandt167, frob167 = the frozen RH.Thesis.Ramanujan167 ones by the recorded source patches) :: RH.Thesis.Bridge167.aut_brandt167
-- (intake copy intake/raw/plans_2026-11-01/connect_flt/Bridge167.lean; laid out at the pin as module Plans.Nov01.Bridge167 = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Bridge167_aut_brandt167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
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

/-- **Rigidity of the Hecke graph** (kernel-checked, replacing the Sage `automorphism_group` computation):
a permutation of the 15 rows whose permutation matrix commutes with `B₂(167)` is the identity or `frob167`. -/
@[blueprint "thm:thesis-bridge167-aut-brandt167"]
theorem aut_brandt167 (σ : Equiv.Perm (Fin 15))
    (h : σ.permMatrix ℤ * brandt167 = brandt167 * σ.permMatrix ℤ) : σ = 1 ∨ σ = frob167 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Bridge167_aut_brandt167.solution

end

end RH.Thesis.Bridge167
