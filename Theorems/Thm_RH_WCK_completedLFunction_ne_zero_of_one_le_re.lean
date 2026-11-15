-- GENERATED statement from intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean@3b734e16 (whole file; commit 3b734e16, plans 2026-11-12/weil criterion k: ChiZeroFamily) :: RH.WCK.completedLFunction_ne_zero_of_one_le_re
-- (intake copy intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean; laid out at the pin as module Plans.Nov12.ChiZeroFamily = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WCK_completedLFunction_ne_zero_of_one_le_re
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.MulChar.Basic

namespace RH.WCK

noncomputable section
open MeasureTheory

/-- `Λ(s, χ) ≠ 0` for `Re s ≥ 1` and `χ` non-trivial, from Mathlib's `LFunction_ne_zero_of_one_le_re` and
`L = Λ / γ`. -/
@[blueprint "thm:rh-wck-completedlfunction-ne-zero-of-one-le-re"]
theorem completedLFunction_ne_zero_of_one_le_re {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 ≤ s.re) : DirichletCharacter.completedLFunction χ s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_WCK_completedLFunction_ne_zero_of_one_le_re.solution

end

end RH.WCK
