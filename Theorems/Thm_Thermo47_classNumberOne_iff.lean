-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.classNumberOne_iff
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_classNumberOne_iff
import Definitions.Def_RH_Lattice_ThermoJitter
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For t=b/a in lowest terms in [0,1], the discriminant b²−4a² has Gauss class number one, that is exactly one reduced form, iff a = 1. -/
@[blueprint "thm:thermo47-classnumberone-iff"]
theorem classNumberOne_iff (a b : ℤ) (ha : 1 ≤ a) (hb0 : 0 ≤ b) (hba : b ≤ a) (hg : Int.gcd a b = 1) :
    (redForms (b ^ 2 - 4 * a ^ 2)).card = 1 ↔ a = 1 := by p2m_exact_reverting @P2MW.S_Thermo47_classNumberOne_iff.solution

end

end Thermo47
