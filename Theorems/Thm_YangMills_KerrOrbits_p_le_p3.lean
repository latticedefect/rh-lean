-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.p_le_p3
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_p_le_p3
import Definitions.Def_U64_KerrOrbits
import Definitions.Def_U64_TraceConcentration
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The doubling defect is at most the tripling defect. -/
@[blueprint "thm:yangmills-kerrorbits-p-le-p3"]
theorem p_le_p3 (n : ℕ) : S.p n ≤ p3 S n := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_p_le_p3.solution

end

end YangMills.KerrOrbits
