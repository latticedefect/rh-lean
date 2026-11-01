-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/CMOrders.lean@39fc6d6 (namespace RH.Thesis.Ricci.CMOrders; lines 136-569, its private FLTPortCopy copy of the FLT definitions left out) :: RH.Thesis.Ricci.CMOrders.mem_Lam1
-- (intake copy intake/raw/plans_2026-10-31/ricci/CMOrders.lean; laid out at the pin as module Plans.Oct31.CMOrders = config preamble + lines 136-569 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_CMOrders_mem_Lam1
import Definitions.Def_RH_Thesis_Ricci_CMOrders
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic

namespace RH.Thesis.Ricci.CMOrders

section
open scoped Quaternion
open _root_.QuaternionAlgebra

@[blueprint "thm:thesis-ricci-cmorders-mem-lam1"]
theorem mem_Lam1 {m : ℤ} {x : BB m} : x ∈ Lam1 m ↔ memO1 x := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_CMOrders_mem_Lam1.solution

end

end RH.Thesis.Ricci.CMOrders
