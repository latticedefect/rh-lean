-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out) :: RH.Thesis.Ricci.CMOrders.jA_eq
-- (intake copy intake/raw/plans_2026-10-31/ricci/CMOrders.lean; laid out at the pin as module Plans.Oct31.CMOrders = config preamble + lines 136-569 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMOrders_jA_eq
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- `j = −e₀ + 2 e₁ + 2 e₂ − 3 e₃`. -/
@[blueprint "thm:thesis-ricci-cmorders-ja-eq"]
theorem jA_eq (m : ℤ) : jA m = (-1 : ℤ) • e0 m + (2 : ℤ) • e1 m + (2 : ℤ) • e2 m + (-3 : ℤ) • e3 m := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMOrders_jA_eq.solution

end

end RH.Thesis.Ricci.CMOrders
