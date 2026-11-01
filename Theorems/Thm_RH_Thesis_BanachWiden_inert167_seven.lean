-- GENERATED statement from intake/raw/plans_2026-11-01/banach/BanachWiden.lean@161d30e (whole file; namespace RH.Thesis.BanachWiden; imports the vendored unit-22 module Vendor.Nov01.WidenCore) :: RH.Thesis.BanachWiden.inert167_seven
-- (intake copy intake/raw/plans_2026-11-01/banach/BanachWiden.lean; laid out at the pin as module Plans.Nov01.BanachWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BanachWiden_inert167_seven
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Defs

namespace RH.Thesis.BanachWiden

section

/-- 167 is inert in `ℤ[(1+√-7)/2]`: `x² + x + 2` has no root mod 167, so `j = -3375` is supersingular mod 167. -/
@[blueprint "thm:thesis-banachwiden-inert167-seven"]
theorem inert167_seven : ∀ x : ZMod 167, x ^ 2 + x + 2 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_BanachWiden_inert167_seven.solution

end

end RH.Thesis.BanachWiden
