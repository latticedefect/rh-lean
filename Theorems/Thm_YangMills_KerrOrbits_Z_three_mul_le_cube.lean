-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.Z_three_mul_le_cube
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_Z_three_mul_le_cube
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- `Z(3n) ≤ Z(n)³`. -/
@[blueprint "thm:yangmills-kerrorbits-z-three-mul-le-cube"]
theorem Z_three_mul_le_cube (n : ℕ) : S.Z (3 * n) ≤ S.Z n ^ 3 := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_Z_three_mul_le_cube.solution

end

end YangMills.KerrOrbits
