-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.pfLevel_of_magicE
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_pfLevel_of_magicE
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
open Finset

/-- For `1 < x` and `C : WeilMagicE x`, `RH.Thesis.Transfer.PFLevel x` holds, where `WeilMagicE x` is a pair of far cosine sums lifting the Euler-completed kernel `Ex` to nonnegative. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-pflevel-of-magice"]
theorem pfLevel_of_magicE {x : ℝ} (hx : 1 < x) (C : WeilMagicE x) : RH.Thesis.Transfer.PFLevel x := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_pfLevel_of_magicE.solution

end

end RH.Hammer.WeilCohnElkies
