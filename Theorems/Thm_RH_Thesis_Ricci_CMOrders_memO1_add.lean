-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out) :: RH.Thesis.Ricci.CMOrders.memO1_add
-- (intake copy intake/raw/plans_2026-10-31/ricci/CMOrders.lean; laid out at the pin as module Plans.Oct31.CMOrders = config preamble + lines 136-569 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMOrders_memO1_add
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Quaternion

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

@[blueprint "thm:thesis-ricci-cmorders-memo1-add"]
theorem memO1_add {m : ℤ} {x y : BB m} (hx : memO1 x) (hy : memO1 y) : memO1 (x + y) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMOrders_memO1_add.solution

end

end RH.Thesis.Ricci.CMOrders
