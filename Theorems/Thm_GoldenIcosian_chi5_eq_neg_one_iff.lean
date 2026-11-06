-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.chi5_eq_neg_one_iff
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_chi5_eq_neg_one_iff
import Definitions.Def_RH_Lattice_GoldenSplit
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.MulChar.Basic

namespace GoldenIcosian

section

/-- For `a : ZMod 5`, `chi5 a = -1` holds exactly when `quadraticChar (ZMod 5) a = -1`. -/
@[blueprint "thm:goldenicosian-chi5-eq-neg-one-iff"]
theorem chi5_eq_neg_one_iff (a : ZMod 5) : chi5 a = -1 ↔ quadraticChar (ZMod 5) a = -1 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_chi5_eq_neg_one_iff.solution

end

end GoldenIcosian
