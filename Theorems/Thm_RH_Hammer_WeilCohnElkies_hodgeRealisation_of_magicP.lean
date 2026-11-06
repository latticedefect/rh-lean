-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.hodgeRealisation_of_magicP
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_hodgeRealisation_of_magicP
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_HodgeRealisation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open RH.Thesis RH.HodgeRealisation MeasureTheory

/-- If `Nonempty (WeilMagicP x)` for every real `x > 1`, then `Nonempty RH.HodgeRealisation.HodgeRealisation`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-hodgerealisation-of-magicp"]
theorem hodgeRealisation_of_magicP (H : ∀ x : ℝ, 1 < x → Nonempty (WeilMagicP x)) :
    Nonempty RH.HodgeRealisation.HodgeRealisation := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_hodgeRealisation_of_magicP.solution

end

end RH.Hammer.WeilCohnElkies
