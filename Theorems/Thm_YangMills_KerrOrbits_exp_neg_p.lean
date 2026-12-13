-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.exp_neg_p
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_exp_neg_p
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- `e^{−p} = Z(2n)/Z(n)²`. -/
@[blueprint "thm:yangmills-kerrorbits-exp-neg-p"]
theorem exp_neg_p (n : ℕ) : Real.exp (-(S.p n)) = S.Z (2 * n) / S.Z n ^ 2 := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_exp_neg_p.solution

end

end YangMills.KerrOrbits
