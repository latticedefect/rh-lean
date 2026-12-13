-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.defect_between
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_defect_between
import Definitions.Def_U64_KerrOrbits
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **The tripling defect lies between the doubling defect and `3/2` of it**:
`1 − e^{−p} ≤ 1 − e^{−p₃} ≤ (3/2)(1 − e^{−p})`. -/
@[blueprint "thm:yangmills-kerrorbits-defect-between"]
theorem defect_between (n : ℕ) :
    1 - Real.exp (-(S.p n)) ≤ 1 - Real.exp (-(p3 S n)) ∧
      1 - Real.exp (-(p3 S n)) ≤ 3 / 2 * (1 - Real.exp (-(S.p n))) := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_defect_between.solution

end

end YangMills.KerrOrbits
