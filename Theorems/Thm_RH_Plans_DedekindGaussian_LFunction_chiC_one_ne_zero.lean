-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.LFunction_chiC_one_ne_zero
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The hypothesis is not vacuous at the pole: `L(1, χ₋₄) ≠ 0` (Mathlib's nonvanishing at `s = 1`). -/
@[blueprint "thm:rh-plans-dedekindgaussian-lfunction-chic-one-ne-zero"]
theorem LFunction_chiC_one_ne_zero : DirichletCharacter.LFunction chiC 1 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero.solution

end

end RH.Plans.DedekindGaussian
