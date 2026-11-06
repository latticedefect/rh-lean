-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.mem_cube
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_mem_cube
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- `(a, b, c) ∈ cube R` iff each coordinate lies in `[-R, R]`. -/
@[blueprint "thm:thermo47-mem-cube"]
theorem mem_cube (R : ℕ) (a b c : ℤ) :
    (a, b, c) ∈ cube R ↔ -(R : ℤ) ≤ a ∧ a ≤ R ∧ -(R : ℤ) ≤ b ∧ b ≤ R ∧ -(R : ℤ) ≤ c ∧ c ≤ R := by p2m_exact_reverting @P2MW.S_Thermo47_mem_cube.solution

end

end Thermo47
