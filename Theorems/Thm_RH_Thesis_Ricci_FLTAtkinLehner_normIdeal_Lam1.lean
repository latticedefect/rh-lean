-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.normIdeal_Lam1
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_Lam1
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

/-- **FLT's `normIdeal Λ₁ p` is the principal ideal `jΛ₁`** (`p = 4m+3` prime). -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-normideal-lam1"]
theorem normIdeal_Lam1 (m : ℤ) (p : ℕ) (hp : (p : ℤ) = 4 * m + 3) (hpp : p.Prime) :
    normIdeal (Lam1 m) p = leftIdeal (Lam1 m) (jB m) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_Lam1.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
