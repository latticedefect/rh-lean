-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.weightK_nonneg
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_weightK_nonneg
import Definitions.Def_U63_DedekindGaussian
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The `ℚ(i)` prime weights are nonnegative: `Λ(n)(1 + χ₋₄(n)) ∈ {0, Λ(n), 2Λ(n)}`. -/
@[blueprint "thm:rh-plans-dedekindgaussian-weightk-nonneg"]
theorem weightK_nonneg (n : ℕ) : 0 ≤ Λ n * (1 + chi4 n) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_weightK_nonneg.solution

end

end RH.Plans.DedekindGaussian
