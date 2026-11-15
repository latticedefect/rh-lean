-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.chi4_cases
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_chi4_cases
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

@[blueprint "thm:rh-plans-dedekindgaussian-chi4-cases"]
theorem chi4_cases (n : ℕ) : chi4 n = 0 ∨ chi4 n = 1 ∨ chi4 n = -1 := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_chi4_cases.solution

end

end RH.Plans.DedekindGaussian
