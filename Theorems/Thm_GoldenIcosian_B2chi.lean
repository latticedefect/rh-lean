-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.B2chi
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_B2chi
import Definitions.Def_RH_Lattice_GoldenSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic

namespace GoldenIcosian

section

/-- The sum $5\sum_{a}\chi_5(a)B_2(a/5)$ equals 4/5, the generalized Bernoulli number $B_{2,\chi_5}$. -/
@[blueprint "thm:goldenicosian-b2chi"]
theorem B2chi : (5 : ℚ) * ∑ a : Fin 5, ((quadraticChar (ZMod 5) (a.val : ZMod 5) : ℤ) : ℚ)
      * (((a.val : ℚ) / 5) ^ 2 - (a.val : ℚ) / 5 + 1 / 6) = 4 / 5 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_B2chi.solution

end

end GoldenIcosian
