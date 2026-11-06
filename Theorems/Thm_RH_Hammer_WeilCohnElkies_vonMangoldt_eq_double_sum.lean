-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.vonMangoldt_eq_double_sum
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_vonMangoldt_eq_double_sum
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

/-- For `1 ≤ n ≤ M`, `Λ n` equals the sum over primes `p ≤ M` and `k ≤ M` with `p ^ k = n` of `log p`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-vonmangoldt-eq-double-sum"]
lemma vonMangoldt_eq_double_sum {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    Λ n = ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k = n then Real.log p else 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_vonMangoldt_eq_double_sum.solution

end

end RH.Hammer.WeilCohnElkies
