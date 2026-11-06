-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.vonMangoldt_regroup
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_vonMangoldt_regroup
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Hammer.WeilCohnElkies

section
open MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- $\sum_{n\le M}\Lambda(n)F(n)=\sum_{p\le M}\sum_k[p^k\le M]\log p\,F(p^k)$. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-vonmangoldt-regroup"]
lemma vonMangoldt_regroup (M : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, Λ n * F n =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k ≤ M then Real.log p * F (p ^ k) else 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_vonMangoldt_regroup.solution

end

end RH.Hammer.WeilCohnElkies
