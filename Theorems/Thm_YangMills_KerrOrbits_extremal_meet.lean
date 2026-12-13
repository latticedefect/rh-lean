-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.extremal_meet
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_extremal_meet
import Definitions.Def_U64_KerrOrbits
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-- **At the extremal spin the horizon and an orbit meet at `M`.** -/
@[blueprint "thm:yangmills-kerrorbits-extremal-meet"]
theorem extremal_meet (M : ℝ) : kerrHorizon M (M ^ 2) M = 0 ∧ PhotonOrbit M (M ^ 2) M := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_extremal_meet.solution

end

end YangMills.KerrOrbits
