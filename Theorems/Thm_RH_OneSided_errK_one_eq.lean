-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean@4fe016ac (lines 7-160; commit 4fe016ac, the Riesz door at every order) :: RH.OneSided.errK_one_eq
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszDoor.lean; laid out at the pin as module Plans.Nov15.RieszDoor = config preamble + lines 7-160 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_errK_one_eq
import Definitions.Def_RieszReader
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- **The order-1 reader is the first Riesz mean**: `errK 1 x = Σ_{n ≤ x} (x − n)(Λ(n) − 1)` for `x ≥ 1`, the weight
`1 − n/x` up to the factor `x`. Abel summation. Proof path: names the smoothing of the Riesz door at order 1. -/
@[blueprint "thm:rh-onesided-errk-one-eq"]
theorem errK_one_eq {x : ℝ} (hx : 1 ≤ x) :
    errK 1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * (Λ n - 1) := by p2m_exact_reverting @P2MW.S_RH_OneSided_errK_one_eq.solution

end

end RH.OneSided
