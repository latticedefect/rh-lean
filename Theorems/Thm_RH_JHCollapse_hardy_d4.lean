-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.JHCollapse.hardy_d4
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_JHCollapse_hardy_d4
import Definitions.Def_RH_DLadderFour
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.JHCollapse

section

/-- For every $T$ there is $t>T$ with the Mellin transform of `P4reg` vanishing at $1+2it$ and at $3+2it$. Proof path: RH.DLadder e8/d4/d2 lines (rh_strip_of_e8_lines, e8_lines_of_rh ...; dimension-collapse route, batch B1) — Hardy on D4 Mellin lines -/
@[blueprint "thm:rh-jhcollapse-hardy-d4"]
theorem hardy_d4 (T : ℝ) : ∃ t : ℝ, T < t ∧
    mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) (1 + 2 * t * Complex.I) = 0 ∧
    mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) (3 + 2 * t * Complex.I) = 0 := by p2m_exact_reverting @P2MW.S_RH_JHCollapse_hardy_d4.solution

end

end RH.JHCollapse
