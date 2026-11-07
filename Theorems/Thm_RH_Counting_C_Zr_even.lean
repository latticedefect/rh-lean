-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.C.Zr_even
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_C_Zr_even
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Counting.C

section
open Complex

/-- Zr(-t) = Zr(t). -/
@[blueprint "thm:rh-counting-c-zr-even"]
theorem Zr_even (t : ℝ) : Zr (-t) = Zr t := by p2m_exact_reverting @P2MW.S_RH_Counting_C_Zr_even.solution

end

end RH.Counting.C
