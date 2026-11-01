-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.normIdeal_Lam0
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_Lam0
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Definitions.Def_RH_Thesis_Ricci_FLTAtkinLehner
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra RH.Thesis.Ricci.CMOrders

/-- **FLT's `normIdeal Λ₀ p` is the principal ideal `jΛ₀`** (`p = 3m+2` an odd prime). -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-normideal-lam0"]
theorem normIdeal_Lam0 (m : ℤ) (p : ℕ) (hp : (p : ℤ) = 3 * m + 2) (hpp : p.Prime) (hp2 : p ≠ 2) :
    normIdeal (Lam0 m) p = leftIdeal (Lam0 m) (jA m) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_Lam0.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
