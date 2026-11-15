-- GENERATED statement from intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean@3b734e16 (whole file; commit 3b734e16, plans 2026-11-12/weil criterion k: ChiZeroFamily) :: RH.WCK.chiC_ne_one
-- (intake copy intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean; laid out at the pin as module Plans.Nov12.ChiZeroFamily = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WCK_chiC_ne_one
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic

namespace RH.WCK

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian

/-- `χ₋₄` is not the trivial character: `χ₋₄(3) = −1`. -/
@[blueprint "thm:rh-wck-chic-ne-one"]
theorem chiC_ne_one : chiC ≠ 1 := by p2m_exact_reverting @P2MW.S_RH_WCK_chiC_ne_one.solution

end

end RH.WCK
