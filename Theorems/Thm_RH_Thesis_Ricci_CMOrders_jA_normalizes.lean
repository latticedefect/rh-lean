-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out) :: RH.Thesis.Ricci.CMOrders.jA_normalizes
-- (intake copy intake/raw/plans_2026-10-31/ricci/CMOrders.lean; laid out at the pin as module Plans.Oct31.CMOrders = config preamble + lines 136-569 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMOrders_jA_normalizes
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Quaternion

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- **`j Λ₀ ⊆ Λ₀ j` and `Λ₀ j ⊆ j Λ₀`**: the flip element normalises the hexagonal order. -/
@[blueprint "thm:thesis-ricci-cmorders-ja-normalizes"]
theorem jA_normalizes (m : ℤ) :
    (∀ x : BA m, memO0 x → ∃ y, memO0 y ∧ jA m * x = y * jA m) ∧
    (∀ x : BA m, memO0 x → ∃ y, memO0 y ∧ x * jA m = jA m * y) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMOrders_jA_normalizes.solution

end

end RH.Thesis.Ricci.CMOrders
