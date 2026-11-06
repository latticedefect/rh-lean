-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.mem_box
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_mem_box
import Definitions.Def_RH_Lattice_ThermoJitter
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- `(a, b, c) ∈ box N` iff `0 ≤ a ≤ N`, `-N ≤ b ≤ N`, `0 ≤ c ≤ N`. -/
@[blueprint "thm:thermo47-mem-box"]
theorem mem_box (N : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ box N ↔ 0 ≤ a ∧ a ≤ N ∧ -(N : ℤ) ≤ b ∧ b ≤ N ∧ 0 ≤ c ∧ c ≤ N := by p2m_exact_reverting @P2MW.S_Thermo47_mem_box.solution

end

end Thermo47
