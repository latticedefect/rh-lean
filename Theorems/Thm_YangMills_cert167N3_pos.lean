-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.cert167N3_pos
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_cert167N3_pos
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Finset.Defs

namespace YangMills

noncomputable section
open Finset

@[blueprint "thm:yangmills-cert167n3-pos"]
theorem cert167N3_pos : 0 < cert167N3 := by p2m_exact_reverting @P2MW.S_YangMills_cert167N3_pos.solution

end

end YangMills
