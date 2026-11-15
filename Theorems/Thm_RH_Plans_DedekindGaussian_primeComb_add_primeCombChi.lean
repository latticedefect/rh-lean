-- GENERATED statement from intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-08/dedekind gaussian: DedekindGaussian) :: RH.Plans.DedekindGaussian.primeComb_add_primeCombChi
-- (intake copy intake/raw/plans_2026-11-08/dedekind_gaussian/DedekindGaussian.lean; laid out at the pin as module Plans.Nov08.DedekindGaussian = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Plans.DedekindGaussian

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The `ℚ(i)` comb is the `ζ` comb plus the twisted comb, with weights `Λ(n)(1 + χ₋₄(n))`. -/
@[blueprint "thm:rh-plans-dedekindgaussian-primecomb-add-primecombchi"]
theorem primeComb_add_primeCombChi (x : ℝ) (g : ℝ → ℝ) :
    primeComb x g + primeCombChi x g
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 + chi4 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi.solution

end

end RH.Plans.DedekindGaussian
