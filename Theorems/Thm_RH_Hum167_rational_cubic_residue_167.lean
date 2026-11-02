-- GENERATED statement from intake/raw/plans_2026-11-02/hum167/Hum167.lean@33a9031b (whole file; commit 33a9031b, 167 is where the cubic and sextic structure cancels) :: RH.Plans.Hum167.rational_cubic_residue_167
-- (intake copy intake/raw/plans_2026-11-02/hum167/Hum167.lean; laid out at the pin as module Plans.Nov02.Hum167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hum167_rational_cubic_residue_167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.ZMod.Defs

namespace RH.Hum167

section

/-- At 167: every nonzero element of `𝔽₁₆₇` is a cubic residue in `𝔽_{167²}`. -/
@[blueprint "thm:rh-hum167-rational-cubic-residue-167"]
theorem rational_cubic_residue_167 (x : ZMod 167) (hx : x ≠ 0) : x ^ ((167 ^ 2 - 1) / 3) = 1 := by p2m_exact_reverting @P2MW.S_RH_Hum167_rational_cubic_residue_167.solution

end

end RH.Hum167
