-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.chi5_values
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_chi5_values
import Definitions.Def_RH_Lattice_GoldenSplit
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic

namespace GoldenIcosian

section

/-- For `a : Fin 5`, the integer `quadraticChar (ZMod 5) (a.val : ZMod 5)` equals the entry of `![0, 1, -1, -1, 1]` at `a`. -/
@[blueprint "thm:goldenicosian-chi5-values"]
theorem chi5_values : ∀ a : Fin 5, (quadraticChar (ZMod 5) (a.val : ZMod 5) : ℤ) = ![0, 1, -1, -1, 1] a := by p2m_exact_reverting @P2MW.S_GoldenIcosian_chi5_values.solution

end

end GoldenIcosian
