-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.normIdeal_le_leftIdeal
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_le_leftIdeal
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

/-- `normIdeal Λ p ≤ jΛ` once every `y ∈ Λ` with `p ∣ nrd y` lies in `jΛ`. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-normideal-le-leftideal"]
theorem normIdeal_le_leftIdeal {j : ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (hN : Normalises Λ j) (p : ℕ)
    (hdiv : ∀ y ∈ Λ, ∀ k : ℤ, nrd y = (p : ℚ) * k → y ∈ leftIdeal Λ j) :
    normIdeal Λ p ≤ leftIdeal Λ j := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_normIdeal_le_leftIdeal.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
