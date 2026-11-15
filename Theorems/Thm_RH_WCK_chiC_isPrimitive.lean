-- GENERATED statement from intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean@3b734e16 (whole file; commit 3b734e16, plans 2026-11-12/weil criterion k: ChiZeroFamily) :: RH.WCK.chiC_isPrimitive
-- (intake copy intake/raw/plans_2026-11-12/weil_criterion_k/ChiZeroFamily.lean; laid out at the pin as module Plans.Nov12.ChiZeroFamily = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_WCK_chiC_isPrimitive
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.DirichletCharacter.Basic

namespace RH.WCK

noncomputable section
open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian

/-- `χ₋₄` is primitive: its conductor is `4`. Proof path: the functional equation of `Λ(·, χ₋₄)`. -/
@[blueprint "thm:rh-wck-chic-isprimitive"]
theorem chiC_isPrimitive : chiC.IsPrimitive := by p2m_exact_reverting @P2MW.S_RH_WCK_chiC_isPrimitive.solution

end

end RH.WCK
