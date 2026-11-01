-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.iteratedDeriv_xiLine_even
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_iteratedDeriv_xiLine_even
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open MeasureTheory

/-- **The moment identity (route 1's start)**: the even Taylor coefficients of `Ξ` at `0` are the moments of Pólya's kernel,
`Ξ^{(2n)}(0) = 4 (-1)^n ∫_0^∞ u^{2n} Φ(u) du`. -/
@[blueprint "thm:thesis-polya-iteratedderiv-xiline-even"]
theorem iteratedDeriv_xiLine_even (n : ℕ) :
    iteratedDeriv (2 * n) xiLine 0 =
      4 * (-1) ^ n * ((∫ u in Set.Ioi (0:ℝ), u ^ (2 * n) * Phi u : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_iteratedDeriv_xiLine_even.solution

end

end RH.Thesis.Polya
