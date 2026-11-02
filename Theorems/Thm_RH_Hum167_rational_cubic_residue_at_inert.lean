-- GENERATED statement from intake/raw/plans_2026-11-02/hum167/Hum167.lean@33a9031b (whole file; commit 33a9031b, 167 is where the cubic and sextic structure cancels) :: RH.Plans.Hum167.rational_cubic_residue_at_inert
-- (intake copy intake/raw/plans_2026-11-02/hum167/Hum167.lean; laid out at the pin as module Plans.Nov02.Hum167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hum167_rational_cubic_residue_at_inert
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Basic

namespace RH.Hum167

section

/-- For `p ≡ 2 (mod 3)`, every element of `𝔽_p` is a cubic residue in `𝔽_{p²}`: `x^{(p²−1)/3} = 1` for `x ≠ 0`. -/
@[blueprint "thm:rh-hum167-rational-cubic-residue-at-inert"]
theorem rational_cubic_residue_at_inert {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2) (x : ZMod p) (hx : x ≠ 0) :
    x ^ ((p ^ 2 - 1) / 3) = 1 := by p2m_exact_reverting @P2MW.S_RH_Hum167_rational_cubic_residue_at_inert.solution

end

end RH.Hum167
