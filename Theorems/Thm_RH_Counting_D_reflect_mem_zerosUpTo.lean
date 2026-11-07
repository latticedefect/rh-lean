-- GENERATED statement from intake/raw/plans_2026-11-01/counting/Counting.lean@6957994d (whole file; commit 6957994d, zero counting, throat correlator, floor-versus-flips (Door-2 verbatim copies stay as helpers)) :: RH.Counting.D.reflect_mem_zerosUpTo
-- (intake copy intake/raw/plans_2026-11-01/counting/Counting.lean; laid out at the pin as module Plans.Nov01.Counting = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Counting_D_reflect_mem_zerosUpTo
import Definitions.Def_RH_DoorsMisc_Counting
import Definitions.Def_RH_Thesis_Reflection
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs

namespace RH.Counting.D

section
open Complex
open RH.Thesis

/-- If `ρ ∈ zerosUpTo T` then `reflect ρ ∈ zerosUpTo T`. -/
@[blueprint "thm:rh-counting-d-reflect-mem-zerosupto"]
theorem reflect_mem_zerosUpTo {T : ℝ} {ρ : ℂ} (h : ρ ∈ zerosUpTo T) :
    RH.Thesis.Reflection.reflect ρ ∈ zerosUpTo T := by p2m_exact_reverting @P2MW.S_RH_Counting_D_reflect_mem_zerosUpTo.solution

end

end RH.Counting.D
