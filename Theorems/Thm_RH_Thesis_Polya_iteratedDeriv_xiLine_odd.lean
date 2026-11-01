-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.iteratedDeriv_xiLine_odd
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_iteratedDeriv_xiLine_odd
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open MeasureTheory

/-- **The odd Taylor coefficients of `Ξ` at `0` vanish**: `Ξ^{(2n+1)}(0) = 0`. -/
@[blueprint "thm:thesis-polya-iteratedderiv-xiline-odd"]
theorem iteratedDeriv_xiLine_odd (n : ℕ) : iteratedDeriv (2 * n + 1) xiLine 0 = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_iteratedDeriv_xiLine_odd.solution

end

end RH.Thesis.Polya
