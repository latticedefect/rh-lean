-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.leftIdeal_le_normIdeal
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_leftIdeal_le_normIdeal
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_QuaternionAlgebra_ReducedNorm
import Definitions.Def_RH_Thesis_Ricci_FLTAtkinLehner
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Defs.PartialOrder

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra
variable {a b : ℚ} {Λ : Submodule ℤ ℍ[ℚ, a, b]}

/-- `jΛ ≤ normIdeal Λ p` when `nrd j = p`. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-leftideal-le-normideal"]
theorem leftIdeal_le_normIdeal {j : ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (hj : j ∈ Λ) (p : ℕ)
    (hn : nrd j = (p : ℚ)) : leftIdeal Λ j ≤ normIdeal Λ p := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_leftIdeal_le_normIdeal.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
