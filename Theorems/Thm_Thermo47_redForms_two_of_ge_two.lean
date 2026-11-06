-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.redForms_two_of_ge_two
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_redForms_two_of_ge_two
import Definitions.Def_RH_Lattice_ThermoJitter
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For coprime a, b with a ≥ 2 and 0 ≤ b ≤ a, discriminant b²−4a² has at least two reduced forms. -/
@[blueprint "thm:thermo47-redforms-two-of-ge-two"]
theorem redForms_two_of_ge_two (a b : ℤ) (ha : 2 ≤ a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg : Int.gcd a b = 1) :
    2 ≤ (redForms (b ^ 2 - 4 * a ^ 2)).card := by p2m_exact_reverting @P2MW.S_Thermo47_redForms_two_of_ge_two.solution

end

end Thermo47
