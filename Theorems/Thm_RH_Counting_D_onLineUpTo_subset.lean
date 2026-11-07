-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.D.onLineUpTo_subset
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_D_onLineUpTo_subset
import Definitions.Def_RH_DoorsMisc_Counting
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- `onLineUpTo T ⊆ zerosUpTo T`. -/
@[blueprint "thm:rh-counting-d-onlineupto-subset"]
theorem onLineUpTo_subset (T : ℝ) : onLineUpTo T ⊆ zerosUpTo T := by p2m_exact_reverting @P2MW.S_RH_Counting_D_onLineUpTo_subset.solution

end

end RH.Counting.D
